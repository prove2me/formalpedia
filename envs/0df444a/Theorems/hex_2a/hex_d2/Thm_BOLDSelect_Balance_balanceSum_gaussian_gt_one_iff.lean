-- Prove2me | Theorems.hex_2a.hex_d2.Thm_BOLDSelect_Balance_balanceSum_gaussian_gt_one_iff
-- name    : BOLDSelect.Balance.balanceSum_gaussian_gt_one_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:07:47.383512+00:00
-- url     : https://prove2.me/theorems/2ad2c896-cbba-58ad-91b1-3215186c6b5a
-- title:
--   Normal form (14) of the total balance test (12)
-- statement:
--   This is the normal-distribution form of the total balance test (12) of BOLD.
--
--   Let each alternative $x$ have the normal sampling family $F_x(\theta)=\mathcal N(\theta,\lambda_x^2)$ with $\lambda_x^2>0$. Fix a state of the algorithm with sample sizes $N_x>0$ for every $x$ and sample means $\theta_x$, and a designated alternative $b$ whose sample mean differs from all others, $\theta_x\neq\theta_b$ for $x\neq b$. Then the test (12),
--
--   $$
--   \sum_{x\neq b}\frac{I_b(u_{b,x};\theta_b)}{I_x(u_{b,x};\theta_x)}>1,
--   $$
--
--   where $u_{b,x}$ solves (10), holds if and only if
--
--   $$
--   \Bigl(\frac{N_b}{\lambda_b}\Bigr)^2<\sum_{x\neq b}\Bigl(\frac{N_x}{\lambda_x}\Bigr)^2 .
--   $$
--
--   This is condition (14) of the source: in the normal case BOLD samples the current leader $b=x^{*,n}$ exactly when (14) holds, and the test no longer depends on the sample means. It is the empirical counterpart of the normal total balance condition (7), $(\alpha_{x^*}/\lambda_{x^*})^2=\sum_{x\neq x^*}(\alpha_x/\lambda_x)^2$.
--
--   **Formalization Note** The family is `Fam x θ = gaussianReal θ (s x)` with nonzero variance `s x` $=\lambda_x^2$, so $(N_x/\lambda_x)^2$ is written `(N x)^2 / s x`; the left side of (12) is `balanceSum`, computed in $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, test (12) of Figure 1 and its normal form (14), p. 3372; normal total balance (7), p. 3371.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem balanceSum_gaussian_gt_one_iff {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (b : Fin M) (hN : ∀ x, 0 < N x)
    (hθ : ∀ x, x ≠ b → θ x ≠ θ b) :
    1 < balanceSum Fam N θ b ↔
      (N b : ℝ) ^ 2 / s b < ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x := by sorry

end BOLDSelect.Balance
