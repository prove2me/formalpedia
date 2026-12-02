-- Prove2me | Theorems.hex_2c.hex_24.Thm_BOLDSelect_Balance_general_optimal_total_balance
-- name    : BOLDSelect.Balance.general_optimal_total_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:18:55.580803+00:00
-- url     : https://prove2.me/theorems/2c24b703-9f17-550c-876f-f6f61aa3cec5
-- title:
--   Optimality condition (5) is necessary: rate ratios sum to one (general families)
-- statement:
--   Optimality condition (5) is necessary for general sampling families: at a positive optimal allocation of problem (2), the rate ratios at the minimisers of (4) sum to one.
--
--   Let the sampling families satisfy the standing parameter-space convention and Assumptions 1–2, with a unique best alternative $x^*$ and at least one other alternative. Suppose also that each derivative $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain, for every $q\in\Theta_z$. For an allocation $\gamma\ge0$ and $x\ne x^*$ let
--
--   $$
--   \Gamma_x(\gamma)=\inf_{v\in[\mu_x,\mu_{x^*}]}\big(\gamma_{x^*}I_{x^*}(v;\mu_{x^*})+\gamma_xI_x(v;\mu_x)\big)
--   $$
--
--   be the pairwise rate (4). Let $\alpha$ be an allocation with $\alpha_x>0$ for every $x$ and $\sum_x\alpha_x=1$, and suppose $\alpha$ is optimal for (2). That is, for every allocation $\gamma\ge0$ with $\sum_x\gamma_x=1$ and every $x\ne x^*$, there is $y\ne x^*$ with $\Gamma_y(\gamma)\le\Gamma_x(\alpha)$. Then there are points $u_x\in[\mu_x,\mu_{x^*}]$, $x\ne x^*$, such that:
--
--   1. $u_x$ attains the infimum defining $\Gamma_x(\alpha)$;
--   2. condition (5) holds:
--   $$
--   \sum_{x\ne x^*}\frac{I_{x^*}(u_x;\mu_{x^*})}{I_x(u_x;\mu_x)}=1 .
--   $$
--
--   This is the necessity half of condition (5) of the source (p. 3371), which the source quotes from Glynn and Juneja (2004) as part of the KKT conditions of (2). The numerator and denominator are the partial derivatives of $\Gamma_x$ with respect to $\alpha_{x^*}$ and $\alpha_x$. Together with the necessity of (6) and the sufficiency theorem `balance_conditions_optimal`, it characterises the optimal allocation by (5)–(6) for general families.
--
--   **Formalization Note** The rates are the $[0,\infty]$-valued `rateE`. The strict-monotonicity hypothesis is the condition `hS` of the corrected main theorem. It makes the minimiser in (4) unique, so that $\Gamma_x$ is differentiable.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), pairwise rates (4) and optimality condition (5), p. 3371 (KKT conditions of Glynn and Juneja 2004).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem general_optimal_total_balance {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (hne : ∃ x, x ≠ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hopt : ∀ γ : Fin M → ℝ, (∀ x, 0 ≤ γ x) → ∑ x, γ x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ y) * rateE Fam y v (μ y)) ≤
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
