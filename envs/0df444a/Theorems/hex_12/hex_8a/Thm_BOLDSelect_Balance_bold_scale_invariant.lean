-- Prove2me | Theorems.hex_12.hex_8a.Thm_BOLDSelect_Balance_bold_scale_invariant
-- name    : BOLDSelect.Balance.bold_scale_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:30:32.696538+00:00
-- url     : https://prove2.me/theorems/128a8bb7-075d-50ab-beff-67fc73eb8ac1
-- title:
--   BOLD depends only on empirical proportions (scale invariance of (10)-(13))
-- statement:
--   BOLD depends only on the empirical proportions: rescaling all sample sizes leaves its statistics and its decisions unchanged.
--
--   Let $N=(N_x)$ be a vector of sample sizes, $\theta=(\theta_x)$ a vector of sample means, and $k\ge1$ an integer. Write $kN$ for the sample sizes $(kN_x)$. Then:
--
--   1. the solution $u_{x,y}$ of (10) is unchanged: $u_{x,y}(kN,\theta)=u_{x,y}(N,\theta)$ for all $x,y$;
--   2. the statistic (11) scales linearly: $\Gamma_{x,y}(kN,\theta)=k\,\Gamma_{x,y}(N,\theta)$;
--   3. the left side of (12) is unchanged, for every designated alternative $b$:
--   $$\sum_{x\ne b}\frac{I_b(u_{b,x};\theta_b)}{I_x(u_{b,x};\theta_x)}\ \text{ is the same at }kN\text{ and at }N;$$
--   4. the choices allowed by Figure 1 are the same: an alternative $c$ is a valid BOLD choice at $(kN,\theta)$ if and only if it is one at $(N,\theta)$.
--
--   This makes precise the remark of the source (p. 3372): "The solution to (10), which we denote by $u^n_{xy}$, is unaffected if we divide by $n$, so it does not matter whether we work with the sample sizes or the empirical proportions." Consequently BOLD's sampling rule is a function of the empirical allocation $N^n/n$ and the sample means alone.
--
--   **Formalization Note** Sample sizes are natural numbers, so rescaling is by a positive integer $k$. The root `root` is the solution of (10) chosen by the definition; it is literally unchanged because the defining equation has the same solution set. Rates and (11)–(12) take values in $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, eqs. (10)-(13) and Figure 1, p. 3372 ('The solution to (10) ... is unaffected if we divide by n, so it does not matter whether we work with the sample sizes or the empirical proportions').

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_scale_invariant {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ)
    (θ : Fin M → ℝ) (k : ℕ) (hk : 0 < k) :
    (∀ x y, root Fam (fun z => k * N z) θ x y = root Fam N θ x y) ∧
    (∀ x y, gammaRate Fam (fun z => k * N z) θ x y = (k : ℝ≥0∞) * gammaRate Fam N θ x y) ∧
    (∀ b, balanceSum Fam (fun z => k * N z) θ b = balanceSum Fam N θ b) ∧
    (∀ c, BOLDChoice Fam (fun z => k * N z) θ c ↔ BOLDChoice Fam N θ c) := by sorry

end BOLDSelect.Balance
