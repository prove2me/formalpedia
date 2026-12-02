-- Prove2me | Theorems.hex_34.hex_b2.Thm_BOLDSelect_Balance_general_optimal_allocation_exists
-- name    : BOLDSelect.Balance.general_optimal_allocation_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:43:24.389595+00:00
-- url     : https://prove2.me/theorems/34b24ebd-3d22-52b0-bc9d-09b5e84defae
-- title:
--   Existence of a positive optimal allocation for problem (2) (general families)
-- statement:
--   The static allocation problem (2) has an optimal solution, and every alternative receives a positive share of the budget in it.
--
--   Let the sampling families satisfy the standing parameter-space convention and Assumptions 1–2, with a unique best alternative $x^*$ and at least one other alternative. For an allocation $\gamma\ge0$ and $x\ne x^*$ let
--
--   $$
--   \Gamma_x(\gamma)=\inf_{v\in[\mu_x,\mu_{x^*}]}\big(\gamma_{x^*}I_{x^*}(v;\mu_{x^*})+\gamma_xI_x(v;\mu_x)\big)
--   $$
--
--   be the pairwise rate (4). Then there is an allocation $\alpha$ such that:
--
--   1. $\alpha_x>0$ for every $x$ and $\sum_x\alpha_x=1$;
--   2. $\alpha$ is optimal for (2): for every allocation $\gamma\ge0$ with $\sum_x\gamma_x=1$ and every $x\ne x^*$, there is $y\ne x^*$ with $\Gamma_y(\gamma)\le\Gamma_x(\alpha)$. Equivalently,
--   $$\min_{y\ne x^*}\Gamma_y(\gamma)\le\min_{x\ne x^*}\Gamma_x(\alpha).$$
--
--   The source (p. 3369) states that "the convex program (2) … yields the optimal allocation $\alpha^*$, which can be further characterized using the KKT conditions". This theorem proves that the maximum in (2) is attained, by an interior point of the simplex, directly from the assumptions and without reference to any algorithm. Together with the uniqueness theorem `general_optimal_allocation_unique`, it shows that "the" optimal allocation $\alpha^*$ is well defined.
--
--   **Formalization Note** The rates are the $[0,\infty]$-valued `rateE`, and optimality is stated in the same $\forall x\,\exists y$ form as in the other optimality theorems of the mission.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), p. 3369 ('The convex program (2) yields the optimal allocation alpha*'), with pairwise rates (4), p. 3370.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem general_optimal_allocation_exists {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (hne : ∃ x, x ≠ xstar) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      ∀ γ : Fin M → ℝ, (∀ x, 0 ≤ γ x) → ∑ x, γ x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (γ y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) := by sorry

end BOLDSelect.Balance
