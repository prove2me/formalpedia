-- Prove2me | Theorems.hex_21.hex_60.Thm_BOLDSelect_Balance_gammaRate_eq_pairwise_rate
-- name    : BOLDSelect.Balance.gammaRate_eq_pairwise_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:46:55.42234+00:00
-- url     : https://prove2.me/theorems/2160cd0f-dd14-5419-aac8-cd2f53f7a6ef
-- title:
--   At the true means, statistic (11) equals the pairwise rate (4) at the sample sizes
-- statement:
--   At the true means, BOLD's statistic (11) is exactly the pairwise rate (4) evaluated at the sample sizes.
--
--   Let the sampling families satisfy the standing parameter-space convention and Assumptions 1–2, with a unique best alternative $x^*$. Fix $x\ne x^*$ and sample sizes $N$ with $N_{x^*}>0$ and $N_x>0$. Evaluate the solution $u_{x^*,x}$ of (10) and the statistic (11) with the sample means replaced by the true means $\mu$. Then
--
--   $$
--   \Gamma_{x^*,x}=N_{x^*}I_{x^*}(u_{x^*,x};\mu_{x^*})+N_xI_x(u_{x^*,x};\mu_x)=\inf_{v\in[\mu_x,\mu_{x^*}]}\big(N_{x^*}I_{x^*}(v;\mu_{x^*})+N_xI_x(v;\mu_x)\big).
--   $$
--
--   Equivalently, writing $n=\sum_zN_z$, the statistic equals $n\,\Gamma_x(N/n)$, where $\Gamma_x$ is the pairwise rate (4) of the empirical allocation $N/n$.
--
--   The source (p. 3372) introduces (11) as "a kind of rescaled, approximate rate function … with the specific case $\Gamma^n_{x^*,x}$ being analogous to $\Gamma_x$". This theorem makes the analogy exact: the only approximation in (11) is the use of sample means in place of the true means.
--
--   **Formalization Note** The statistic is `gammaRate Fam N μ xstar x`, computed at the true means. The root of (10) is the one chosen by `root`, and rates take values in $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (10)-(11), p. 3372 ('a kind of rescaled, approximate rate function ... Gamma^n_{x*,x} being analogous to Gamma_x'), and pairwise rate (4), p. 3370.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_eq_pairwise_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (x : Fin M) (hx : x ≠ xstar) (N : Fin M → ℕ) (h1 : 0 < N xstar) (h2 : 0 < N x) :
    gammaRate Fam N μ xstar x =
      ⨅ v ∈ Icc (μ x) (μ xstar), (N xstar : ℝ≥0∞) * rateE Fam xstar v (μ xstar) +
        (N x : ℝ≥0∞) * rateE Fam x v (μ x) := by sorry

end BOLDSelect.Balance
