-- Prove2me | Theorems.hex_2e.hex_af.Thm_RobustOpt2009_RobustMDP_RobustDP_ellipsoid_row_max_bound
-- name    : RobustOpt2009.RobustMDP.RobustDP.ellipsoid_row_max_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:22:49.158224+00:00
-- url     : https://prove2.me/theorems/2eafe251-7c10-5538-90a4-170adc9cc676
-- title:
--   Closed-form bound on the worst-case expectation over an ellipsoidal uncertainty set
-- statement:
--   An explicit upper bound for the inner maximization in the robust Bellman recursion under the ellipsoidal uncertainty model.
--
--   Let $q\in\mathbb R^n$ with $\sum_jq_j=1$, let $H\succ0$ be a symmetric positive definite $n\times n$ matrix and $\rho\ge0$, and consider the ellipsoidal model (e) of Section 13.2:
--   $$
--   \mathcal P(\rho)=\big\{p\in\Delta_n:\ (p-q)^TH(p-q)\le\rho^2\big\}.
--   $$
--   Let $v\in\mathbb R^n$ be a value vector, let $\kappa\in\mathbb R$, and let $y\in\mathbb R^n$ solve $Hy=v-\kappa\mathbf 1$, where $\mathbf 1$ is the all-ones vector. Then every $p\in\mathcal P(\rho)$ satisfies
--   $$
--   p^Tv\ \le\ q^Tv+\rho\,\sqrt{y^THy}\ =\ q^Tv+\rho\,\sqrt{(v-\kappa\mathbf 1)^TH^{-1}(v-\kappa\mathbf 1)} .
--   $$
--   Consequently $\max_{p\in\mathcal P(\rho)}p^Tv\le q^Tv+\rho\min_{\kappa}\|v-\kappa\mathbf 1\|_{H^{-1}}$.
--
--   In the robust Bellman recursion (13.3.1), each step requires maximizing the linear form $p\mapsto p^Tv_{t+1}$ over the uncertainty sets. For the ellipsoidal model, this bound gives a closed-form, conservative surrogate for that maximum: the nominal expectation plus a penalty proportional to the radius $\rho$ and to the $H^{-1}$-dispersion of the value vector. The free shift $\kappa$ reflects that only deviations of $v$ from a constant matter, since $\sum_j(p_j-q_j)=0$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (e) 'ellipsoidal model' P(rho) = {p in Delta_n : (p-q)^T H (p-q) <= rho^2}, p. 348; inner maximization in recursion (13.3.1), p. 349; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem ellipsoid_row_max_bound {n : ℕ} (q v y : Fin n → ℝ) (κ ρ : ℝ) (hρ : 0 ≤ ρ)
    (hq : ∑ j, q j = 1) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (hy : ∀ i, ∑ j, H i j * y j = v i - κ) :
    ∀ p ∈ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧
        ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) ≤ ρ ^ 2},
      ∑ j, p j * v j ≤ ∑ j, q j * v j + ρ * Real.sqrt (∑ i, ∑ j, y i * H i j * y j) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
