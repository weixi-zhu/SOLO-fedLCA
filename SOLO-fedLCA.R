



###########################
# load all needed packages

library(dplyr)
library(tidyr)
library(tibble)
library(purrr)
library(parallel)
library(MCMCpack)
library(pracma)
library(quadprog)
library(broom)
library(emmeans)
library(survival)
library(survminer)
library(ggplot2)
library(ComplexHeatmap)
library(circlize)
library(grid)
library(scales)
library(fmsb)
library(future)
library(future.apply)

###############################################
# Helper functions
###############################################


# observed log-likelihood of one site
# assume binary categorical variables and log-normally distributed continuous variables
loglike_single <- function(my_beta1, my_mu, my_sigma, my_gammas, k = NA) {
  data_k <- my_data[[k]]
  n_k <- n_site[k] # sample size of k-th dataset
  loglike_mat <- matrix(0, nrow = n_k, ncol = l) # log-likelihood matrix

  # ----- binary variables -----
  if (d1 > 0) {
    x_bin <- as.matrix(data_k[, 1:d1, drop = FALSE])
    for (ll in seq_len(l)) {
      p_ll <- my_beta1[ll, ]
      logdens <- matrix(0, nrow = n_k, ncol = d1)
      for (j in 1:d1) {
        xj <- x_bin[, j]
        logdens[, j] <- ifelse(!is.na(xj) & xj == 1, log(p_ll[j]),
          ifelse(!is.na(xj) & xj == 0, log(1 - p_ll[j]), 0)
        )
      }
      loglike_mat[, ll] <- rowSums(logdens)
    }
  }

  # ----- continuous variables (log-normal) -----
  if (d > d1) {
    x_cont <- as.matrix(data_k[, (d1 + 1):d, drop = FALSE])
    for (ll in seq_len(l)) {
      logdens_mat <- matrix(0, nrow = n_k, ncol = ncol(x_cont))
      for (j in seq_len(ncol(x_cont))) {
        xj <- x_cont[, j]
        logdens_mat[, j] <- ifelse(is.na(xj), 0,
          dlnorm(xj,
            meanlog = my_mu[ll, j],
            sdlog = my_sigma[ll, j],
            log = TRUE
          )
        )
      }
      loglike_mat[, ll] <- loglike_mat[, ll] + rowSums(logdens_mat)
    }
  }

  # ----- add log mixing proportions -----
  loglike_mat <- sweep(loglike_mat, 2, log(my_gammas), "+")

  # ----- total log-likelihood -----
  # (log-sum-exp per subject)
  res <- sum(apply(loglike_mat, 1, function(x) {
    m <- max(x)
    m + log(sum(exp(x - m))) # log-sum-exp
  }))

  res
}


# observed log-likelihood: do the same job as loglike_single()
# in different parameterization and programming style
loglike_obs <- function(my_theta, k = NA) {
  # ----- index boundaries -----
  idx_beta1_end <- l * d1
  idx_mu_end <- idx_beta1_end + l * d2
  idx_sigma_end <- idx_mu_end + l * d2

  # ----- slice theta into components -----
  my_beta1 <- matrix(my_theta[1:idx_beta1_end], nrow = l, ncol = d1)
  my_mu <- matrix(my_theta[(idx_beta1_end + 1):idx_mu_end],
    nrow = l, ncol = d2
  )
  my_sigma <- matrix(my_theta[(idx_mu_end + 1):idx_sigma_end],
    nrow = l, ncol = d2
  )
  my_gamma <- matrix(my_theta[-(1:idx_sigma_end)],
    nrow = s, ncol = l, byrow = TRUE
  )
  my_gammas <- my_gamma[k, ]

  dat <- as.matrix(my_data[[k]])
  n_i <- n_site[k]

  res <- 0
  for (i in seq_len(n_i)) {
    yi <- dat[i, ]
    y_bin <- yi[1:d1]
    y_cont <- yi[(d1 + 1):d]

    like_tmp <- rep(1, l)
    for (ll in seq_len(l)) {
      ## ----- binary variables -----
      valid_bin <- !is.na(y_bin)
      if (any(valid_bin)) {
        b1 <- my_beta1[ll, valid_bin]
        yb <- y_bin[valid_bin]
        like_tmp[ll] <- like_tmp[ll] * prod(b1^yb * (1 - b1)^(1 - yb))
      }

      ## ----- continuous variables (log-normal) -----
      valid_cont <- is.finite(y_cont)
      if (any(valid_cont)) {
        mu_ll <- my_mu[ll, valid_cont]
        sig_ll <- my_sigma[ll, valid_cont]
        like_tmp[ll] <- like_tmp[ll] * prod(
          dlnorm(y_cont[valid_cont], meanlog = mu_ll, sdlog = sig_ll)
        )
      }
      like_tmp[ll] <- like_tmp[ll] * my_gammas[ll]
    }
    res <- res + log(sum(like_tmp))
  }
  res
}

# pooled observed log-likelihood across all sites
loglike_pooled <- function(my_beta1, my_mu, my_sigma, my_gamma) {
  res <- 0

  for (k in seq_len(s)) {
    data_k <- my_data[[k]]
    n_k <- n_site[k]
    gammas_k <- my_gamma[k, ]
    loglike_mat <- matrix(0, nrow = n_k, ncol = l)

    # ----- binary variables -----
    if (d1 > 0) {
      x_bin <- as.matrix(data_k[, 1:d1, drop = FALSE])
      for (ll in seq_len(l)) {
        p_ll <- my_beta1[ll, ]
        logdens <- matrix(0, nrow = n_k, ncol = d1)
        for (j in 1:d1) {
          xj <- x_bin[, j]
          logdens[, j] <- ifelse(!is.na(xj) & xj == 1, log(p_ll[j]),
            ifelse(!is.na(xj) & xj == 0, log(1 - p_ll[j]), 0)
          )
        }
        loglike_mat[, ll] <- rowSums(logdens)
      }
    }

    # ----- continuous variables (log-normal) -----
    if (d > d1) {
      x_cont <- as.matrix(data_k[, (d1 + 1):d, drop = FALSE])
      for (ll in seq_len(l)) {
        logdens_mat <- matrix(0, nrow = n_k, ncol = ncol(x_cont))
        for (j in seq_len(ncol(x_cont))) {
          xj <- x_cont[, j]
          logdens_mat[, j] <- ifelse(is.na(xj), 0,
            dlnorm(xj,
              meanlog = my_mu[ll, j],
              sdlog = my_sigma[ll, j],
              log = TRUE
            )
          )
        }
        loglike_mat[, ll] <- loglike_mat[, ll] + rowSums(logdens_mat)
      }
    }

    # ----- add log mixing proportions -----
    loglike_mat <- sweep(loglike_mat, 2, log(gammas_k), "+")

    # ----- total log-likelihood -----
    # (log-sum-exp per subject)
    res <- res + sum(apply(loglike_mat, 1, function(x) {
      m <- max(x)
      m + log(sum(exp(x - m)))
    }))
  }

  res
}



# posterior class probabilities for one site at final fitted parameters
compute_posterior_site <- function(my_beta1, my_mu, my_sigma, my_gammas, k) {
  data_k <- my_data[[k]]
  n_k <- n_site[k]

  like_mat <- matrix(1, nrow = n_k, ncol = l)

  # binary variables
  if (d1 > 0) {
    x_bin <- as.matrix(data_k[, 1:d1, drop = FALSE])

    for (ll in seq_len(l)) {
      lik_ll <- rep(1, n_k)

      for (j in seq_len(d1)) {
        xj <- x_bin[, j]
        p <- my_beta1[ll, j]

        lik_ll <- lik_ll *
          ifelse(!is.na(xj) & xj == 1, p,
            ifelse(!is.na(xj) & xj == 0, 1 - p, 1)
          )
      }

      like_mat[, ll] <- like_mat[, ll] * lik_ll
    }
  }

  # continuous variables
  d2_tmp <- d - d1
  if (d2_tmp > 0) {
    x_cont <- as.matrix(data_k[, (d1 + 1):d, drop = FALSE])

    for (ll in seq_len(l)) {
      lik_ll <- like_mat[, ll]

      for (j in seq_len(d2_tmp)) {
        xj <- x_cont[, j]

        lik_ll <- lik_ll *
          ifelse(!is.na(xj),
            dlnorm(
              xj,
              meanlog = my_mu[ll, j],
              sdlog = my_sigma[ll, j]
            ),
            1
          )
      }

      like_mat[, ll] <- lik_ll
    }
  }

  like_mat <- sweep(like_mat, 2, my_gammas, "*")
  row_sum <- rowSums(like_mat)

  like_mat / row_sum
}

# majorization function for beta
majorize_beta <- function(my_beta) {
  # unpack parameter vector
  d2 <- d - d1
  my_beta1 <- matrix(my_beta[1:(l * d1)], nrow = l, ncol = d1)
  my_mu <- matrix(my_beta[(l * d1 + 1):(l * d1 + l * d2)],
    nrow = l, ncol = d2
  )
  my_sigma <- matrix(my_beta[(l * d1 + l * d2 + 1):(l * d1 + l * d2 + l * d2)],
    nrow = l, ncol = d2
  )

  # data for site 1 (lead site)
  data1 <- my_data[[1]]

  # ---------- binary part ----------
  x_bin <- as.matrix(data1[, 1:d1, drop = FALSE])

  mat_a <- matrix(0, nrow = l, ncol = d1)
  mat_b <- matrix(0, nrow = l, ncol = d1)

  for (ll in seq_len(l)) {
    w <- exp_con[, ll] # n-vector of weights for class ll
    mat_a[ll, ] <- colSums(x_bin * w, na.rm = TRUE)
    mat_b[ll, ] <- colSums((1 - x_bin) * w, na.rm = TRUE)
  }

  res1 <- sum(mat_a * log(my_beta1) + mat_b * log(1 - my_beta1))

  # ---------- continuous part (log-normal) ----------
  if (d2 > 0) {
    x_cont <- as.matrix(data1[, (d1 + 1):d, drop = FALSE])
    for (ll in seq_len(l)) {
      w <- exp_con[, ll]
      for (j in 1:d2) {
        xj <- x_cont[, j]
        logdens <- dlnorm(xj,
          meanlog = my_mu[ll, j],
          sdlog = my_sigma[ll, j],
          log = TRUE
        )
        res1 <- res1 + sum(logdens * w, na.rm = TRUE)
      }
    }
  }

  # ---------- majorization part ----------
  diff_beta <- my_beta - beta_old
  lin_part <- l_beta + c(ll_beta_full %*% (theta_old - theta_initial))
  res2 <- sum(lin_part * diff_beta) +
    as.numeric(t(diff_beta) %*% ll_beta %*% diff_beta)

  res1 + res2
}

#############################################################

# majorization function for both beta and gamma
my_criterion <- function(my_beta, my_gamma) {
  # --- unpack beta without extra copying ---
  d2 <- d - d1
  my_beta1 <- my_beta[seq_len(l * d1)]
  dim(my_beta1) <- c(l, d1)

  my_mu <- my_beta[(l * d1 + 1):(l * d1 + l * d2)]
  dim(my_mu) <- c(l, d2)

  my_sigma <- my_beta[(l * d1 + l * d2 + 1):(l * d1 + l * d2 + l * d2)]
  dim(my_sigma) <- c(l, d2)

  # --- main log-likelihood term ---
  res1 <- loglike_single(
    my_beta1 = my_beta1,
    my_mu = my_mu,
    my_sigma = my_sigma,
    my_gammas = my_gamma[1, ],
    k = 1
  )

  # --- gradient and hessian adjustment ---
  theta_current <- c(my_beta, as.vector(t(my_gamma)))
  diff_theta <- theta_current - theta_initial

  res2 <- sum(diff_theta * total_grad)
  res3 <- 0.5 * as.numeric(t(diff_theta) %*% total_hess %*% diff_theta)

  res1 + res2 + res3
}


# weighted M-step updates with variable-specific observed denominators
weighted_binary_update <- function(x_bin, w, old = NULL, eps = 1e-8) {
  obs <- !is.na(x_bin)
  num <- colSums(ifelse(obs, x_bin, 0) * w)
  den <- colSums(obs * w)
  est <- num / den
  if (!is.null(old)) {
    bad <- !is.finite(est)
    est[bad] <- old[bad]
  }
  pmin(pmax(est, eps), 1 - eps)
}

weighted_lognormal_update <- function(x_cont, w, old_mu = NULL, old_sigma = NULL, eps = 1e-8) {
  log_x <- log(x_cont)
  obs <- !is.na(log_x)
  den <- colSums(obs * w)

  mu <- colSums(ifelse(obs, log_x, 0) * w) / den
  if (!is.null(old_mu)) {
    bad_mu <- !is.finite(mu)
    mu[bad_mu] <- old_mu[bad_mu]
  }

  diff <- sweep(log_x, 2, mu, "-")
  sigma <- sqrt(colSums(ifelse(obs, diff^2, 0) * w) / den)
  if (!is.null(old_sigma)) {
    bad_sigma <- !is.finite(sigma)
    sigma[bad_sigma] <- old_sigma[bad_sigma]
  }
  sigma <- pmax(sigma, eps)

  list(mu = mu, sigma = sigma)
}

active_index_site <- function(k, l, s, d1, d2) {
  # Site k's likelihood depends only on shared beta/mu/sigma and gamma_k.
  p_beta <- l * d1 + l * d2 + l * d2
  gamma_idx <- p_beta + ((k - 1) * l + seq_len(l))
  c(seq_len(p_beta), gamma_idx)
}

compute_site_grad_hess_reduced <- function(loglike_obs_fun, theta_ref, k, l, s, d1, d2) {
  p_theta <- length(theta_ref)
  active_idx <- active_index_site(k, l = l, s = s, d1 = d1, d2 = d2)
  theta_active <- theta_ref[active_idx]

  f_active <- function(theta_active_new) {
    theta_full <- theta_ref
    theta_full[active_idx] <- theta_active_new
    loglike_obs_fun(theta_full, k = k)
  }

  grad_active <- pracma::grad(f = f_active, x0 = theta_active)
  hess_active <- pracma::hessian(f = f_active, x0 = theta_active)

  grad_full <- rep(0, p_theta)
  hess_full <- matrix(0, nrow = p_theta, ncol = p_theta)
  grad_full[active_idx] <- grad_active
  hess_full[active_idx, active_idx] <- hess_active

  list(grad = grad_full, hess = hess_full)
}


##########################################################

# function for generating simulated dataset
data_gen <- function(
  l = 3,          # number of latent classes
  s = 5,          # number of sites
  n_site = rep(300, 5),  # sample size for each site
  d1 = 9,         # number of binary variables
  d2 = 1,         # number of continuous variables
  missing_rate = 0.05, # allow approximately 5% missing values
  seed = 101
) {

  set.seed(seed)

  d <- d1 + d2
  n <- sum(n_site)

  # ----- true latent class parameters -----

  # class-specific Bernoulli probabilities (random)
  beta1_true <- matrix(runif(l * d1, 0.1, 0.9), nrow = l, ncol = d1)

  # class-specific lognormal parameters
  mu_true    <- matrix(runif(l * d2, -1.6, -0.4), nrow = l, ncol = d2)
  sigma_true <- matrix(runif(l * d2, 0.4, 1.0), nrow = l, ncol = d2)

  # site-specific mixing proportions
  gamma_true <- matrix(NA, s, l)
  for (k in seq_len(s)) gamma_true[k, ] <- MCMCpack::rdirichlet(1, rep(5, l))

  # ----- generate site data -----
  my_data <- vector("list", s)

  # survival parameters
  shape_male <- 1
  shape_mace <- 1
  scale_male <- c(2000, 1500, 1000)
  scale_mace <- c(6000, 5000, 4000)

  # validation variable names (generic)
  validation_vars <- paste0("val_bin_", seq_len(10))

  # class-specific validation probabilities (random)
  prob_validation <- lapply(
    seq_along(validation_vars),
    function(j) runif(l, 0.1, 0.9)
  )
  names(prob_validation) <- validation_vars


  for (k in seq_len(s)) {

    n_k <- n_site[k]
    z   <- sample(seq_len(l), n_k, replace = TRUE, prob = gamma_true[k, ])

    # -------------------------
    # latent class variables
    # -------------------------
    dat <- matrix(NA, n_k, d)

    for (i in 1:n_k) {
      ll <- z[i]

      # binary variables
      dat[i, 1:d1] <- rbinom(d1, 1, beta1_true[ll, ])

      # continuous variables
      if (d2 > 0) {
        dat[i, (d1 + 1):d] <- rlnorm(
          d2,
          meanlog = mu_true[ll, ],
          sdlog   = sigma_true[ll, ]
        )
      }
    }

    dat <- as.data.frame(dat)
    colnames(dat) <- paste0("x", seq_len(d))   # generic names only

    # -------------------------
    # demographics
    # -------------------------
    dat$age    <- round(rnorm(n_k, 67, 10))
    dat$gender <- rbinom(n_k, 1, 0.25)
    dat$race   <- rbinom(n_k, 1, 0.77)

    # -------------------------
    # survival outcomes
    # -------------------------
    male_time  <- rep(NA, n_k)
    male_event <- rep(NA, n_k)
    mace_time  <- rep(NA, n_k)
    mace_event <- rep(NA, n_k)

    for (i in 1:n_k) {
      cls <- z[i]

      t1 <- rweibull(1, shape_male, scale_male[cls])
      male_time[i]  <- min(t1, 365)
      male_event[i] <- as.integer(t1 <= 365)

      t2 <- rweibull(1, shape_mace, scale_mace[cls])
      mace_time[i]  <- min(t2, 365)
      mace_event[i] <- as.integer(t2 <= 365)
    }

    dat$male_timing <- round(male_time, 1)
    dat$ae_male     <- male_event
    dat$mace_timing <- round(mace_time, 1)
    dat$ae_mace     <- mace_event

    # -------------------------
    # validation variables (random probs)
    # -------------------------
    for (v in validation_vars) {
      dat[[v]] <- rbinom(n_k, 1, prob_validation[[v]][z])
    }

    # -------------------------
    # introduce missingness (only class-defining variables)
    # -------------------------
    miss_mask <- matrix(runif(n_k * d) < missing_rate, n_k, d)
    dat[, paste0("x", seq_len(d))][miss_mask] <- NA

    # latent class label (optional truth)
    dat$true_class <- z

    my_data[[k]] <- dat
  }

  inst <- paste0("Institution_", seq_len(s))

  list(
    my_data = my_data,
    inst = inst,
    n_site = n_site,
    n = n,
    d = d,
    d1 = d1,
    d2 = d2,
    beta1_true = beta1_true,
    mu_true = mu_true,
    sigma_true = sigma_true,
    gamma_true = gamma_true
  )
}


##########################################################
## synthetic data mimic real PAD data
##########################################################

l <- 3 # number of latent classes
s <- 7 # number of sites
n_site <- c(770, 518, 364, 180, 166, 164, 105) # sample size for each site
d1_all <- 17  # number of binary variables
d2_all <- 1 # number of continuous variables

data_simulation <- data_gen(
  s = s,
  l = l,
  n_site = n_site,
  d1 = d1_all,
  d2 = d2_all,
  missing_rate = 0.05,
  seed = 2026
)

my_data_all <- data_simulation$my_data
inst    <- data_simulation$inst
n       <- data_simulation$n
d_all <- data_simulation$d
tol <- 1e-3
iter_max <- 20
eps_par <- 1e-4
n_cap <- max(n_site)

# name variables

bin_names  <- paste0("bin", seq_len(d1_all))
cont_names <- paste0("cont", seq_len(d2_all))

x_names <- c(bin_names, cont_names)

for (k in seq_len(s)) {
  colnames(my_data_all[[k]])[1:d_all] <- x_names
}


# choose any subset you want for LCA
lca_bin_idx <- 1:9
lca_cont_idx <- 1
lca_bin_names <- bin_names[lca_bin_idx]
lca_cont_names <- cont_names[lca_cont_idx]

lca_vars <- c(lca_bin_names, lca_cont_names)

d1 <- length(lca_bin_names)
d2 <- length(lca_cont_names)
d  <- d1 + d2

# data list for LCA
my_data <- lapply(my_data_all, function(df) {
  df[, lca_vars, drop = FALSE]
})


# validation data list
all_vars <- colnames(my_data_all[[1]])

validation_vars <- c(x_names, "age", "gender", "race")

my_data_validation <- lapply(my_data_all, function(df) {
  df[, validation_vars, drop = FALSE]
})


##########################################################
## EM algorithm
##########################################################

# local and average
gamma_initial <- rdirichlet(n = s, alpha = rep(10, l))
beta1_initial <- matrix(runif(n = l * d1, min = 0.2, max = 0.8),
  nrow = l, ncol = d1
)
mu_initial <- matrix(rlnorm(n = l * d2, meanlog = -1, sdlog = 1),
	nrow = l, ncol = d2)
sigma_initial <- matrix(runif(n = l * d2, min = 0.5, max = 1.5),
	nrow = l, ncol = d2)


gamma_local <- matrix(NA, nrow = s, ncol = l)
beta1_local <- array(NA, dim = c(l, d1, s))
mu_local <- array(NA, dim = c(l, d2, s))
sigma_local <- array(NA, dim = c(l, d2, s))


for (k in seq_len(s)) {
  n_k <- n_site[k]
  data_k <- my_data[[k]]

  # split data
  x_bin <- as.matrix(data_k[, 1:d1, drop = FALSE])
  d2 <- d - d1
  if (d2 > 0) {
    x_cont <- as.matrix(data_k[, (d1 + 1):d, drop = FALSE])
    log_x_cont <- log(x_cont)
  }

  # initialize parameters
  gammas_old <- gamma_initial[k, ]
  beta1_old <- beta1_initial
  mu_old <- mu_initial
  sigma_old <- sigma_initial

  beta1_new <- beta1_old
  mu_new <- mu_old
  sigma_new <- sigma_old

  iter <- 0
  increment <- Inf

  while ((increment > tol) && (iter < iter_max)) {
    ## ---------------- E-step ----------------
    like_mat <- matrix(1, nrow = n_k, ncol = l)

    # binary part
    if (d1 > 0) {
      for (ll in seq_len(l)) {
        lik_ll <- rep(1, n_k)
        for (j in 1:d1) {
          xj <- x_bin[, j]
          p <- beta1_old[ll, j]
          lik_ll <- lik_ll *
            ifelse(!is.na(xj) & xj == 1, p,
              ifelse(!is.na(xj) & xj == 0, 1 - p, 1)
            )
        }
        like_mat[, ll] <- like_mat[, ll] * lik_ll
      }
    }

    # continuous part (log-normal)
    if (d2 > 0) {
      for (ll in seq_len(l)) {
        lik_ll <- rep(1, n_k)
        for (j in 1:d2) {
          xj <- x_cont[, j]
          lik_ll <- lik_ll *
            ifelse(!is.na(xj),
              dlnorm(xj,
                meanlog = mu_old[ll, j],
                sdlog = sigma_old[ll, j]
              ),
              1
            )
        }
        like_mat[, ll] <- like_mat[, ll] * lik_ll
      }
    }

    # multiply by mixing proportions
    like_mat <- sweep(like_mat, 2, gammas_old, "*")

    # posterior probs
    row_sums <- rowSums(like_mat)
    exp_con <- like_mat / row_sums

    ## ---------------- M-step ----------------
    # gammas
    gammas_new <- colSums(exp_con) / n_k

    # update beta1 using variable-specific observed denominators
    if (d1 > 0) {
      for (ll in seq_len(l)) {
        beta1_new[ll, ] <- weighted_binary_update(
          x_bin = x_bin,
          w = exp_con[, ll],
          old = beta1_old[ll, ],
          eps = eps_par
        )
      }
    }

    # update mu, sigma for log-normal using variable-specific observed denominators
    if (d2 > 0) {
      for (ll in seq_len(l)) {
        tmp_update <- weighted_lognormal_update(
          x_cont = x_cont,
          w = exp_con[, ll],
          old_mu = mu_old[ll, ],
          old_sigma = sigma_old[ll, ],
          eps = eps_par
        )
        mu_new[ll, ] <- tmp_update$mu
        sigma_new[ll, ] <- tmp_update$sigma
      }
    }

    ## ---------------- increment ----------------
    new_ll <- loglike_single(
      beta1_new, mu_new, sigma_new, gammas_new, k
    )
    old_ll <- loglike_single(
      beta1_old, mu_old, sigma_old, gammas_old, k
    )
    increment <- new_ll - old_ll

    if (!is.finite(increment) || increment < -1e-8) {
      message("Local EM update rejected at site ", k,
              " and iteration ", iter,
              " because the log-likelihood decreased.")
      break
    }

    # prepare next iter using the latest accepted update
    gammas_old <- gammas_new
    beta1_old <- beta1_new
    mu_old <- mu_new
    sigma_old <- sigma_new

    iter <- iter + 1
  }

  # save latest accepted local EM estimates
  gamma_local[k, ] <- gammas_old
  beta1_local[, , k] <- beta1_old
  mu_local[, , k] <- mu_old
  sigma_local[, , k] <- sigma_old
}


beta1_ave <- apply(beta1_local, c(1, 2), mean)
mu_ave <- apply(mu_local, c(1, 2), mean)
sigma_ave <- apply(sigma_local, c(1, 2), mean)



#############################################################

# MM with local as initial estimator

gamma_initial <- gamma_local

beta1_new <- beta1_old <- beta1_initial <- as.matrix(beta1_local[, , 1])
mu_new <- mu_old <- mu_initial <- as.matrix(mu_local[, , 1])
sigma_new <- sigma_old <- sigma_initial <- as.matrix(sigma_local[, , 1])


for (k in 2:s) {
  n_k <- n_site[k]
  data_k <- my_data[[k]]

  # split data
  x_bin <- as.matrix(data_k[, 1:d1, drop = FALSE])
  d2 <- d - d1
  if (d2 > 0) {
    x_cont <- as.matrix(data_k[, (d1 + 1):d, drop = FALSE])
  }

  gammas_old <- gamma_initial[k, ]
  exp_con <- matrix(0, n_k, l)

  iter <- 0
  increment <- Inf

  while ((increment > tol) && (iter < iter_max)) {
    ## -------- E-step --------
    like_mat <- matrix(1, nrow = n_k, ncol = l)

    # binary variables
    if (d1 > 0) {
      for (ll in seq_len(l)) {
        lik_ll <- rep(1, n_k)
        for (j in 1:d1) {
          xj <- x_bin[, j]
          p <- beta1_initial[ll, j]
          lik_ll <- lik_ll *
            ifelse(!is.na(xj) & xj == 1, p,
              ifelse(!is.na(xj) & xj == 0, 1 - p, 1)
            )
        }
        like_mat[, ll] <- like_mat[, ll] * lik_ll
      }
    }

    # continuous variables (log-normal)
    if (d2 > 0) {
      for (ll in seq_len(l)) {
        lik_ll <- rep(1, n_k)
        for (j in 1:d2) {
          xj <- x_cont[, j]
          lik_ll <- lik_ll *
            ifelse(!is.na(xj),
              dlnorm(xj,
                meanlog = mu_initial[ll, j],
                sdlog = sigma_initial[ll, j]
              ),
              1
            )
        }
        like_mat[, ll] <- like_mat[, ll] * lik_ll
      }
    }

    # multiply by current mixing proportions
    like_mat <- sweep(like_mat, 2, gammas_old, "*")

    # posterior probabilities
    row_sums <- rowSums(like_mat)
    exp_con <- like_mat / row_sums

    ## -------- M-step --------
    gammas_new <- colSums(exp_con) / n_k

    ## -------- increment --------
    increment <-
      loglike_single(
        beta1_initial, mu_initial, sigma_initial,
        gammas_new, k
      ) -
      loglike_single(
        beta1_initial, mu_initial, sigma_initial,
        gammas_old, k
      )

    if (!is.finite(increment) || increment < -1e-8) {
      message("Gamma-only EM update rejected at site ", k,
              " and iteration ", iter,
              " because the log-likelihood decreased.")
      break
    }

    gammas_old <- gammas_new
    iter <- iter + 1
  }

  gamma_initial[k, ] <- gammas_old
}


theta_initial <- c(
  c(beta1_initial), c(mu_initial), c(sigma_initial),
  c(t(gamma_initial))
)

total_grad <- rep(0, length(theta_initial))
total_hess <- matrix(0, length(theta_initial), length(theta_initial))


################################
# compute gradient and Hessian

plan(multisession, workers = parallel::detectCores() - 1)

results <- future_lapply(2:s, function(k) {
  compute_site_grad_hess_reduced(
    loglike_obs_fun = loglike_obs,
    theta_ref = theta_initial,
    k = k,
    l = l,
    s = s,
    d1 = d1,
    d2 = d2
  )
})

total_grad <- Reduce("+", lapply(results, `[[`, "grad"))
total_hess <- Reduce("+", lapply(results, `[[`, "hess"))
################################


l_beta <- total_grad[1:(l * d1 + l * d2 + l * d2)]
ll_beta <- total_hess[
  1:(l * d1 + l * d2 + l * d2),
  1:(l * d1 + l * d2 + l * d2)
]
ll_beta_full <- total_hess[1:(l * d1 + l * d2 + l * d2), ]

l_gamma_list <- as.list(rep(NA, s))
ll_gamma_full_list <- as.list(rep(NA, s))
ll_gamma_list <- as.list(rep(NA, s))

for (k in 2:s) {
  l_gamma_list[[k]] <-
    total_grad[(l * d1 + l * d2 + l * d2 + 1 + (k - 1) * l):
    (l * d1 + l * d2 + l * d2 + k * l)]
  ll_gamma_full_list[[k]] <-
    total_hess[
      (l * d1 + l * d2 + l * d2 + 1 + (k - 1) * l):
      (l * d1 + l * d2 + l * d2 + k * l),
      c(
        1:(l * d1 + l * d2 + l * d2),
        (l * d1 + l * d2 + l * d2 + 1 + (k - 1) * l):
        (l * d1 + l * d2 + l * d2 + k * l)
      )
    ]
  ll_gamma_list[[k]] <-
    total_hess[
      (l * d1 + l * d2 + l * d2 + 1 + (k - 1) * l):
      (l * d1 + l * d2 + l * d2 + k * l),
      (l * d1 + l * d2 + l * d2 + 1 + (k - 1) * l):
      (l * d1 + l * d2 + l * d2 + k * l)
    ]
}

#######################################################

gamma_new <- gamma_old <- gamma_initial

theta_old <- c(c(beta1_old), c(mu_old), c(sigma_old), c(t(gamma_old)))
beta_old <- c(c(beta1_old), c(mu_old), c(sigma_old))

iter <- 0
increment <- Inf

amat <- cbind(rep(1, l), diag(rep(1, l)))
bvec <- c(1, rep(eps_par, l))

exp_con <- matrix(NA, nrow = n_site[1], ncol = l)

while ((increment > tol) && (iter < iter_max)) {
  ## -------- E-step (site 1 only) --------
  n1 <- n_site[1]
  data1 <- my_data[[1]]

  # split data
  x_bin <- as.matrix(data1[, 1:d1, drop = FALSE])
  d2 <- d - d1
  if (d2 > 0) {
    x_cont <- as.matrix(data1[, (d1 + 1):d, drop = FALSE])
  }

  like_mat <- matrix(1, nrow = n1, ncol = l)

  # binary part
  if (d1 > 0) {
    for (ll in seq_len(l)) {
      lik_ll <- rep(1, n1)
      for (j in 1:d1) {
        xj <- x_bin[, j]
        p <- beta1_old[ll, j]
        lik_ll <- lik_ll *
          ifelse(!is.na(xj) & xj == 1, p,
            ifelse(!is.na(xj) & xj == 0, 1 - p, 1)
          )
      }
      like_mat[, ll] <- lik_ll
    }
  }

  # continuous part (log-normal)
  if (d2 > 0) {
    for (ll in seq_len(l)) {
      lik_ll <- like_mat[, ll]
      for (j in 1:d2) {
        xj <- x_cont[, j]
        lik_ll <- lik_ll *
          ifelse(!is.na(xj),
            dlnorm(xj,
              meanlog = mu_old[ll, j],
              sdlog = sigma_old[ll, j]
            ),
            1
          )
      }
      like_mat[, ll] <- lik_ll
    }
  }

  # multiply by gamma for site 1
  like_mat <- sweep(like_mat, 2, gamma_old[1, ], "*")

  # posterior probs
  row_sum <- rowSums(like_mat)
  exp_con <- like_mat / row_sum

  gamma_new[1, ] <- colSums(exp_con) / n1

  ## -------- M-step (beta update) --------
  res_iter <- optim(
    par = c(beta_old),
    fn = majorize_beta,
    method = "L-BFGS-B",
    lower = c(rep(eps_par, l * d1), rep(-Inf, l * d2), rep(eps_par, l * d2)),
    upper = c(rep(1 - eps_par, l * d1), rep(Inf, l * d2), rep(Inf, l * d2)),
    control = list(fnscale = -1, maxit = 20, trace = 1, REPORT = 1)
  )
  beta_new <- res_iter$par


  ## -------- M-step (gamma update via QP) --------
  for (k in 2:s) {
    theta_old_site <- c(beta1_old, mu_old, sigma_old, gamma_old[k, ])
    theta_init_site <- c(
      beta1_initial, mu_initial, sigma_initial,
      gamma_initial[k, ]
    )

    linear_term <- l_gamma_list[[k]] +
      c(ll_gamma_full_list[[k]] %*% (theta_old_site - theta_init_site)) -
      2 * ll_gamma_list[[k]] %*% c(gamma_old[k, ])
    quad_term <- ll_gamma_list[[k]]

    gamma_new[k, ] <- solve.QP(
      Dmat = -2 * quad_term,
      dvec = c(linear_term),
      Amat = amat,
      bvec = bvec,
      meq  = 1
    )$solution
  }

  ## -------- Convergence check --------
  increment <-
    my_criterion(beta_new, gamma_new) -
    my_criterion(beta_old, gamma_old)
  message("Increment: ", format(increment, digits = 6))

  # Stop immediately if improvement is non-positive
  if (increment <= 0) {
    message(
      "Non-positive increment detected. Stopping early at iteration ",
      iter
    )
    break
  }

  beta_old <- beta_new
  gamma_old <- gamma_new
  theta_old <- c(beta_old, as.vector(t(gamma_old)))

  iter <- iter + 1
  message("Finished iteration ", iter)
}


# Use the latest accepted MM update. If the last proposed update was rejected,
# beta_new/gamma_new correspond to that rejected proposal, while beta_old/gamma_old
# remain the latest accepted values.
beta_final <- beta_old
gamma_final <- gamma_old

beta1_mm <- matrix(beta_final[1:(l * d1)], nrow = l, ncol = d1)
mu_mm <- matrix(beta_final[(l * d1 + 1):(l * d1 + l * d2)],
  nrow = l, ncol = d2
)
sigma_mm <- matrix(beta_final[(l * d1 + l * d2 + 1):
  (l * d1 + l * d2 + l * d2)], nrow = l, ncol = d2)
gamma_mm <- gamma_final


rownames(gamma_mm) <- paste("Institution", seq_len(s))
colnames(gamma_mm) <- paste("Class", seq_len(l))
colnames(beta1_mm) <- colnames(my_data[[1]][1:d1])
rownames(beta1_mm) <- paste("Class", seq_len(l))
colnames(mu_mm) <- colnames(sigma_mm) <- colnames(my_data[[1]][(d1 + 1):d])
rownames(mu_mm) <- rownames(sigma_mm) <- paste("Class", seq_len(l))

#######################
# prepare data

# Recompute posterior class probabilities at the final accepted MM estimator.
# This ensures class assignments and all downstream summaries use the final fit.
exp_con <- compute_posterior_site(
  my_beta1 = beta1_mm,
  my_mu = mu_mm,
  my_sigma = sigma_mm,
  my_gammas = gamma_mm[1, ],
  k = 1
)

class_assign_inst_lead <- max.col(exp_con)
df <- my_data_all[[1]]
df <- cbind(df, class_assign_inst_lead = class_assign_inst_lead)

# average posterior probability of class membership
colMeans(exp_con[class_assign_inst_lead == 1, ])[1]
colMeans(exp_con[class_assign_inst_lead == 2, ])[2]
colMeans(exp_con[class_assign_inst_lead == 3, ])[3]




###############################################################
# Consistent class colors across all plots

class_colors <- c(
  "Class 1" = "#4DAF4A",
  "Class 2" = "firebrick",
  "Class 3" = "deepskyblue2"
)

# heatmap color scale

col_fun <- colorRamp2(c(0, 0.5, 1),
  c("#FC8D59", "#FFFFBF", "#91CF60")
)

############################################################
# Figure 1

prob_mat <- beta1_mm
rownames(prob_mat) <- paste("Class", 1:3)

# Rotate matrix: rows = variables, columns = latent classes
prob_mat_rot <- t(prob_mat)

# Create heatmap
ht <- Heatmap(
  prob_mat_rot,
  name = "Probability",
  col = col_fun,
  cluster_rows = FALSE,
  cluster_columns = FALSE,
  show_row_dend = FALSE,
  show_column_dend = FALSE,

  # axis labels
  row_names_side = "left",
  column_names_side = "bottom",
  column_names_rot = 0,

  # text styling
  row_names_gp = gpar(fontsize = 11, fontface = "bold"),
  column_names_gp = gpar(fontsize = 11, fontface = "bold"),

  # titles
  row_title = "Binary Variables",
  row_title_gp = gpar(fontsize = 12, fontface = "bold"),
  column_title = "Latent Classes",
  column_title_gp = gpar(fontsize = 12, fontface = "bold"),

  # legend
  heatmap_legend_param = list(
    title_gp = gpar(fontsize = 11, fontface = "bold"),
    labels_gp = gpar(fontsize = 10),
    legend_height = unit(3, "cm")
  ),

  # appearance
  border = TRUE,
  rect_gp = gpar(col = "grey90", lwd = 0.4)
)

draw(ht)

###############################################################
# Figure 2

radar_df <- round(as.data.frame(prob_mat)[, c(
  "bin1",
  "bin2",
  "bin3",
  "bin4",
  "bin5"
)], 2)

# add min/max rows required by fmsb
radar_df <- rbind(rep(1, ncol(radar_df)), rep(0, ncol(radar_df)), radar_df)
# define colors
radar_colors <- unname(class_colors)


# Plot
par(mar = c(1.5, 2, 3, 2))
radarchart(
  radar_df,
  axistype = 1,
  pcol = radar_colors,
  plwd = 2.5,
  plty = 1,
  pfcol = scales::alpha(radar_colors, 0.3),
  cglcol = "grey70",
  cglty = 1,
  cglwd = 0.8,
  axislabcol = "grey30",
  caxislabels = seq(0, 1, 0.2),
  vlcex = 1.1
  # title = "Profile of Key Binary Variables Across Latent Classes"
)

# Add legend
legend(
  "topright",
  legend = paste("Class", 1:3),
  col = radar_colors,
  lty = 1,
  lwd = 2.5,
  bty = "n",
  cex = 1.0,
  inset = 0.05
)



############################################################
# Figure 3

df_tmp <- my_data_validation[[1]]

idx_valid <- !is.na(df_tmp)
df_tmp[!idx_valid] <- 0

num_validation <- t(df_tmp) %*% exp_con
den_validation <- t(idx_valid * 1) %*% exp_con

prob_mat_validation <- t(num_validation / den_validation)

rownames(prob_mat_validation) <- paste("Class", seq_len(ncol(exp_con)))

# rotate: rows = variables, columns = classes
prob_mat_validation_rot <- t(prob_mat_validation)

ht_validation <- Heatmap(
  prob_mat_validation_rot,
  name = "Probability",
  col = col_fun,
  cluster_rows = FALSE,
  cluster_columns = FALSE,
  show_row_dend = FALSE,
  show_column_dend = FALSE,

  # axis labels
  row_names_side = "left",
  column_names_side = "bottom",
  column_names_rot = 0,

  # text styling
  row_names_gp = gpar(fontsize = 11, fontface = "bold"),
  column_names_gp = gpar(fontsize = 11, fontface = "bold"),

  # titles
  # row_title = "Validation Variables (Posterior-weighted)",
  row_title = "Binary Variables",
  row_title_gp = gpar(fontsize = 12, fontface = "bold"),
  column_title = "Latent Classes",
  column_title_gp = gpar(fontsize = 12, fontface = "bold"),

  # legend
  heatmap_legend_param = list(
    title_gp = gpar(fontsize = 11, fontface = "bold"),
    labels_gp = gpar(fontsize = 10),
    legend_height = unit(3, "cm")
  ),

  # appearance
  border = TRUE,
  rect_gp = gpar(col = "grey90", lwd = 0.4)
)

draw(ht_validation)


############################################################
# Figure 4

# continuous variable validation: fitted vs posterior-weighted Empirical

# class-specific fitted parameters
params <- tibble(
  Class = paste("Class", 1:3),
  mu    = round(mu_mm, 2),
  sigma = round(sigma_mm, 2),
  color = class_colors[paste("Class", 1:3)]
)

k <- nrow(params)

x_grid <- seq(0.05, 3, length.out = 1000)

cont1  <- df$cont1

# ---- fitted densities from model ----
densities <- params |>
  mutate(data = map2(mu, sigma, ~ tibble(
    Cont = x_grid,
    Density = dlnorm(x_grid, meanlog = .x, sdlog = .y)
  ))) |>
  dplyr::select(Class, color, data) |>
  unnest(data) |>
  mutate(model = "Fitted log-normal")


# Weighted bandwidth selector

weighted_bw <- function(x, w) {
  mu <- sum(w * x)
  sigma <- sqrt(sum(w * (x - mu)^2))
  n_eff <- 1 / sum(w^2)
  1.06 * sigma * n_eff^(-1 / 5)
}


# ---- posterior-weighted empirical KDE ----
weighted_kdes <- map_dfr(1:k, function(kk) {

  w <- exp_con[, kk]

  # keep only valid cont1
  valid_idx <- is.finite(cont1)
  cont1_k <- cont1[valid_idx]
  w_k   <- w[valid_idx]

  # renormalize weights
  w_k <- w_k / sum(w_k)

  # weighted bandwidth
  bw_k <- weighted_bw(cont1_k, w_k)

  kd <- density(
    cont1_k,
    weights = w_k,
    from = 0.05, to = 3,
    n = 1000,
    bw = bw_k
  )

  tibble(
    Cont     = kd$x,
    Density = kd$y,
    Class   = paste("Class", kk),
    color   = params$color[kk],
    model   = "Posterior-weighted empirical"
  )
})


# ---- combine ----
combined <- bind_rows(densities, weighted_kdes)

combined$model <- factor(
  combined$model,
  levels = c("Fitted log-normal", "Posterior-weighted empirical")
)


# ---- plot ----
p_cont1 <- ggplot(combined, aes(
  x = Cont, y = Density,
  color = Class, linetype = model
)) +
  geom_area(
    data = subset(combined, model == "Fitted log-normal"),
    aes(fill = Class),
    alpha = 0.20,
    position = "identity"
  ) +
  geom_line(linewidth = 1.0) +
  scale_color_manual(values = params$color, name = "Latent Class") +
  scale_fill_manual(values = params$color, name = "Latent Class") +
  scale_linetype_manual(values = c("solid", "dashed")) +
  guides(linetype = "none") +
  labs(
    subtitle = "Solid = fitted log-normal,  Dashed = posterior-weighted empirical KDE",
    x = "Continuous Variable",
    y = "Density"
  ) +
  theme_bw(base_size = 14) +
  theme(
    plot.subtitle = element_text(size = 12, hjust = 0.5),
    legend.position = "top",
    legend.title = element_text(face = "bold"),
    panel.grid.minor = element_blank(),
    panel.grid.major = element_line(color = "grey85")
  )

print(p_cont1)




############################################################
# Figure 5

# ---- Pie charts  ----

gamma_mm_tmp <- as.data.frame(gamma_mm) |>
  rownames_to_column(var = "Institution")

df_long <- gamma_mm_tmp |>
  pivot_longer(
    cols = starts_with("Class"),
    names_to = "Class",
    values_to = "Proportion"
  )


inst_order  <- unique(df_long$Institution)
inst_labels <- setNames(LETTERS[seq_along(inst_order)], inst_order)

df_long$Institution <- factor(
  df_long$Institution,
  levels = inst_order,
  labels = inst_labels[inst_order]
)

# Percent labels
df_pie <- df_long |>
  mutate(percent_label = sprintf("%.1f%%", Proportion * 100))

pie_plot <- ggplot(df_pie, aes(x = "", y = Proportion, fill = Class)) +
  geom_col(width = 1, color = "white") +
  coord_polar(theta = "y") +
  facet_wrap(~ Institution, nrow = 2) +
  geom_text(
    aes(label = percent_label),
    position = position_stack(vjust = 0.5),
    color = "white",
    size = 3.5,
    fontface = "bold"
  ) +
  scale_fill_manual(values = class_colors) +
  guides(fill = guide_legend(title = NULL)) +
  theme_minimal(base_size = 12) +
  theme(
    strip.text = element_text(size = 18, face = "bold"),
    legend.position = "bottom",
    panel.grid = element_blank(),
    panel.background = element_rect(fill = "white", color = NA),
    plot.background = element_rect(fill = "white", color = NA),
    axis.text = element_blank(),
    axis.title = element_blank(),
    axis.ticks = element_blank()
  )

print(pie_plot)


##########################
# logisitic regression and survival analysis


###############################################################
# Latent class factor
df$latent_class <- factor(
  df$class_assign_inst_lead,
  levels = c(1, 2, 3),
  labels = c("Class 1", "Class 2", "Class 3")
)

table(df$latent_class)

###############################################################
# Logistic Regression — MALE

fit_unadj_male <- glm(ae_male ~ latent_class, data = df, family = binomial())
fit_adj_male   <- glm(ae_male ~ latent_class + age + gender + race,
                      data = df, family = binomial())

summary(fit_unadj_male)
summary(fit_adj_male)


# odds ratios + 95% CI
or_unadj_male <- exp(cbind(OR = coef(fit_unadj_male),
                           confint(fit_unadj_male)))
or_adj_male   <- exp(cbind(OR = coef(fit_adj_male),
                           confint(fit_adj_male)))

print(or_unadj_male)
print(or_adj_male)


results_unadj_male <- tidy(fit_unadj_male, exponentiate = TRUE, conf.int = TRUE)
results_adj_male   <- tidy(fit_adj_male,   exponentiate = TRUE, conf.int = TRUE)

print(results_unadj_male)
print(results_adj_male)


###############################################################
# Estimated marginal probabilities — MALE

emm_unadj_male <- emmeans(fit_unadj_male, ~ latent_class, type = "response")
emm_adj_male   <- emmeans(fit_adj_male,   ~ latent_class, type = "response")

print(emm_unadj_male)
print(emm_adj_male)

pairs(emm_unadj_male, adjust = "bonferroni")
pairs(emm_adj_male,   adjust = "bonferroni")



###############################################################
# Logistic Regression — MACE

fit_unadj_mace <- glm(ae_mace ~ latent_class, data = df, family = binomial())
fit_adj_mace   <- glm(ae_mace ~ latent_class + age + gender + race,
                      data = df, family = binomial())

summary(fit_unadj_mace)
summary(fit_adj_mace)

# odds ratios + 95% CI
or_unadj_mace <- exp(cbind(OR = coef(fit_unadj_mace),
                           confint(fit_unadj_mace)))
or_adj_mace   <- exp(cbind(OR = coef(fit_adj_mace),
                           confint(fit_adj_mace)))

print(or_unadj_mace)
print(or_adj_mace)

results_unadj_mace <- tidy(fit_unadj_mace, exponentiate = TRUE, conf.int = TRUE)
results_adj_mace   <- tidy(fit_adj_mace,   exponentiate = TRUE, conf.int = TRUE)

print(results_unadj_mace)
print(results_adj_mace)


###############################################################
# Estimated marginal probabilities — MACE

emm_unadj_mace <- emmeans(fit_unadj_mace, ~ latent_class, type = "response")
emm_adj_mace   <- emmeans(fit_adj_mace,   ~ latent_class, type = "response")

print(emm_unadj_mace)
print(emm_adj_mace)

pairs(emm_unadj_mace, adjust = "bonferroni")
pairs(emm_adj_mace,   adjust = "bonferroni")


###############################################################
# Figure 6

# Proportion bar plots

male_prop <- data.frame(
  Class = levels(df$latent_class),
  MALE_Prob = tapply(df$ae_male, df$latent_class, mean)
)

p_male_prop <- ggplot(male_prop, aes(x = Class, y = MALE_Prob, fill = Class)) +
  geom_col(width = 0.6) +
  geom_text(
    aes(label = scales::percent(MALE_Prob, accuracy = 0.1)),
    vjust = -0.5, size = 5
  ) +
  scale_fill_manual(values = class_colors) +
  scale_y_continuous(labels = scales::percent_format(accuracy = 1)) +
  labs(
    x = NULL,
    y = "MALE Probability"
  ) +
  theme_classic(base_size = 16) +
  theme(
    legend.position = "none"
  )

print(p_male_prop)


mace_prop <- data.frame(
  Class = levels(df$latent_class),
  MACE_Prob = tapply(df$ae_mace, df$latent_class, mean)
)

p_mace_prop <- ggplot(mace_prop, aes(x = Class, y = MACE_Prob, fill = Class)) +
  geom_col(width = 0.6) +
  geom_text(
    aes(label = scales::percent(MACE_Prob, accuracy = 0.1)),
    vjust = -0.5, size = 5
  ) +
  scale_fill_manual(values = class_colors) +
  scale_y_continuous(labels = scales::percent_format(accuracy = 1)) +
  labs(
    x = NULL,
    y = "MACE Probability"
  ) +
  theme_classic(base_size = 16) +
  theme(
    legend.position = "none"
  )

print(p_mace_prop)


###############################################################
# Figure 7

###############################################################
# 1-year MALE indicator

df <- df |>
  mutate(ae_male_365 = ifelse(male_timing < 365 & ae_male == 1, 1, 0))

# Kaplan–Meier — MALE

fit_km_male <- survfit(Surv(male_timing, ae_male_365) ~ latent_class, data = df)

# KM plot
km_male_plot <- ggsurvplot(
  fit_km_male,
  data        = df,
  risk.table  = FALSE,
  pval        = TRUE,
  conf.int    = FALSE,
  palette     = class_colors,
  ggtheme     = theme_classic(base_size = 16),
  legend.title = "Latent Class",
  legend.labs  = c("Class 1", "Class 2", "Class 3"),
  xlab        = "Time (days)",
  ylab        = "MALE-free Survival Probability",
  break.time.by = 60
)

print(km_male_plot)

# log-rank test
survdiff(Surv(male_timing, ae_male_365) ~ latent_class, data = df)

pairwise_survdiff(
  Surv(male_timing, ae_male_365) ~ latent_class,
  data = df,
  p.adjust.method = "bonferroni"
)


# Cox model
cox_male_unadj <- coxph(Surv(time = df$male_timing, event = df$ae_male_365) ~
  latent_class, data = df)
summary(cox_male_unadj)

cox_male_adj <- coxph(Surv(time = df$male_timing, event = df$ae_male_365) ~
  latent_class + age + gender + race, data = df)
summary(cox_male_adj)

# AFT model
aft_male_unadj <- survreg(Surv(time = df$male_timing, event = df$ae_male_365) ~
  latent_class, data = df, dist = "weibull")
summary(aft_male_unadj)

aft_male_adj <- survreg(Surv(time = df$male_timing, event = df$ae_male_365) ~
  latent_class + age + gender + race, data = df, dist = "weibull")
summary(aft_male_adj)

###############################################################
# 1-year MACE indicator

df <- df |>
  mutate(ae_mace_365 = ifelse(mace_timing < 365 & ae_mace == 1, 1, 0))

# Kaplan–Meier — MACE

fit_km_mace <- survfit(Surv(mace_timing, ae_mace_365) ~ latent_class, data = df)

# KM plot
km_mace_plot <- ggsurvplot(
  fit_km_mace,
  data         = df,
  risk.table   = FALSE,
  pval         = TRUE,
  conf.int     = FALSE,
  palette      = class_colors,
  ggtheme      = theme_classic(base_size = 16),
  legend.title = "Latent Class",
  legend.labs  = c("Class 1", "Class 2", "Class 3"),
  xlab         = "Time (days)",
  ylab         = "MACE-free Survival Probability",
  break.time.by = 60
)

print(km_mace_plot)

# Log-rank test
survdiff(Surv(mace_timing, ae_mace_365) ~ latent_class, data = df)

pairwise_survdiff(
  Surv(mace_timing, ae_mace_365) ~ latent_class,
  data = df,
  p.adjust.method = "bonferroni"
)


# Cox model
cox_mace_unadj <- coxph(Surv(time = df$mace_timing, event = df$ae_mace_365) ~
  latent_class, data = df)
summary(cox_mace_unadj)

cox_mace_adj <- coxph(Surv(time = df$mace_timing, event = df$ae_mace_365) ~
  latent_class + age + gender + race, data = df)
summary(cox_mace_adj)

# AFT model
aft_mace_unadj <- survreg(Surv(time = df$mace_timing, event = df$ae_mace_365) ~
  latent_class, data = df, dist = "weibull")
summary(aft_mace_unadj)

aft_mace_adj <- survreg(Surv(time = df$mace_timing, event = df$ae_mace_365) ~
  latent_class + age + gender + race, data = df, dist = "weibull")
summary(aft_mace_adj)
