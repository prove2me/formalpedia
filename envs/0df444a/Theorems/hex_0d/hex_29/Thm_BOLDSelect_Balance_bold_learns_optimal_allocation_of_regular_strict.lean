-- Prove2me | Theorems.hex_0d.hex_29.Thm_BOLDSelect_Balance_bold_learns_optimal_allocation_of_regular_strict
-- name    : BOLDSelect.Balance.bold_learns_optimal_allocation_of_regular_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:56:26.396171+00:00
-- url     : https://prove2.me/theorems/0d29097f-81d6-5f88-ba5a-8daa7ff554c6
-- title:
--   BOLD learns the optimal static allocation (general families, corrected hypotheses)
-- statement:
--   BOLD learns the optimal static allocation: under the corrected hypotheses of the main theorem, the sampling proportions converge almost surely to an allocation that is optimal for problem (2).
--
--   Let $M>2$ alternatives have sampling distributions $F_x=\mathrm{Fam}_x(\mu_x)$ with distinct means and a unique best alternative $x^*$. Suppose the standing parameter-space convention and Assumptions 1–3 of the source hold. Suppose also:
--
--   1. local non-degeneracy: near every $q\in\Theta_x$, $\kappa|v-\theta|\le|D_x(v;\theta)|\le L|v-\theta|$ for some $0<\kappa\le L$;
--   2. strict monotonicity: $u\mapsto D_x(u;\theta)$ is strictly increasing on the effective domain, where $D_x=\partial I_x/\partial u$.
--
--   Run BOLD (Figure 1) on independent samples with initial estimates in $\Theta$, and let $N^n_x$ be the number of samples of $x$ among the first $n$. Then there is an allocation $\alpha$ such that:
--
--   1. $\alpha_x>0$ for every $x$ and $\sum_x\alpha_x=1$;
--   2. $\alpha$ is optimal for (2): for every allocation $\beta\ge0$ with $\sum_x\beta_x=1$ and every $x\ne x^*$ there is $y\ne x^*$ with
--   $$\inf_{v\in[\mu_y,\mu_{x^*}]}\big(\beta_{x^*}I_{x^*}(v;\mu_{x^*})+\beta_yI_y(v;\mu_y)\big)\le\inf_{v\in[\mu_x,\mu_{x^*}]}\big(\alpha_{x^*}I_{x^*}(v;\mu_{x^*})+\alpha_xI_x(v;\mu_x)\big);$$
--   3. almost surely, $N^n_x/n\to\alpha_x$ for every $x$.
--
--   This is the general-family form of the source's headline claim that the optimal static allocation "can provably be learned by a computationally efficient and tuning-free sequential algorithm" (p. 3373). The source's Theorems 3–4 state it at the level of the statistics (12)–(13); here the empirical allocation itself converges to an optimal allocation. The extra hypotheses replace Assumption 4 and exclude the non-unique-root pathology of rate functions with linear pieces.
--
--   **Formalization Note** The hypotheses are those of `bold_learns_optimality_conditions_of_regular_strict` (`hReg`, `hS`). The rates are the $[0,\infty]$-valued `rateE`, and $N^n_x$ is `sampleCount`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), conditions (5)-(6), pp. 3370-3371; §4, 'BOLD learns the solution to (5)-(6), with probability 1', pp. 3372-3373; Theorems 1-4 and their proof outlines, pp. 3373-3375; 'can provably be learned', p. 3373.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_optimal_allocation_of_regular_strict
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hReg : ∀ x, ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
