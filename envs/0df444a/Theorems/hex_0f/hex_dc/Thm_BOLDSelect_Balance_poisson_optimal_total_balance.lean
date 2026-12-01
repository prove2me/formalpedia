-- Prove2me | Theorems.hex_0f.hex_dc.Thm_BOLDSelect_Balance_poisson_optimal_total_balance
-- name    : BOLDSelect.Balance.poisson_optimal_total_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:48:25.512697+00:00
-- url     : https://prove2.me/theorems/0fdcb614-e94e-53fa-af99-b75f0e02125f
-- title:
--   Poisson families: optimal allocations satisfy the total balance (5)
-- statement:
--   For Poisson sampling distributions, an optimal allocation of problem (2) satisfies the total balance condition (5).
--
--   Let the alternatives have Poisson sampling distributions with means $\mu_x>0$, with rate function $I(v;\theta)=v\log(v/\theta)-v+\theta$ for $v>0$. Let $x^*$ be the unique best alternative, and assume there is at least one other alternative. For an allocation $\gamma$ and $x\ne x^*$, the pairwise rate (4) is
--
--   $$
--   \Gamma_x(\gamma)=\inf_{v\in[\mu_x,\mu_{x^*}]}\Big\{\gamma_{x^*}I(v;\mu_{x^*})+\gamma_xI(v;\mu_x)\Big\}.
--   $$
--
--   Let $\alpha$ be a positive allocation with $\sum_x\alpha_x=1$ that is optimal among positive allocations. That is, for every positive $\beta$ with $\sum_x\beta_x=1$ and every $x\ne x^*$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(\alpha)$. Then there are points $u_x\in[\mu_x,\mu_{x^*}]$, $x\ne x^*$, such that:
--
--   1. $u_x$ attains the infimum defining $\Gamma_x(\alpha)$;
--   2. the total balance condition (5) holds:
--
--   $$
--   \sum_{x\ne x^*}\frac{I(u_x;\mu_{x^*})}{I(u_x;\mu_x)}=1 .
--   $$
--
--   This is the total balance condition (5) of Glynn and Juneja (2004), which the source uses as part of the characterisation of the optimal allocation and as the target that BOLD learns (Theorem 3). Together with `poisson_optimal_individual_balance` (condition (6)) and the sufficiency theorem `balance_conditions_optimal`, it shows that for Poisson families a positive allocation is optimal for problem (2) exactly when it satisfies (5) and (6).
--
--   **Formalization Note** The conclusion is stated in the form of the hypotheses `hu`, `hmin`, `h5` of `balance_conditions_optimal`, with rates in $[0,\infty]$ written via `rateE`. The family is `Fam x θ = if 0 < θ then (poissonMeasure θ.toNNReal).map Nat.cast else dirac θ`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), rates (4), optimality conditions (5)-(6) after Glynn and Juneja (2004), pp. 3370-3371; Theorem 3, p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem poisson_optimal_total_balance {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1) (hne : ∃ x, x ≠ xstar)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) :
    ∃ u : Fin M → ℝ, (∀ x, x ≠ xstar → u x ∈ Icc (μ x) (μ xstar)) ∧
      (∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar),
        ENNReal.ofReal (α xstar) * rateE Fam xstar (u x) (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x (u x) (μ x) ≤
        ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) ∧
      ∑ x ∈ univ.erase xstar, rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = 1 := by sorry

end BOLDSelect.Balance
