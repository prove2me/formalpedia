-- Prove2me | Theorems.hex_43.hex_59.Thm_BOLDSelect_Balance_bold_learns_static_allocation_of_regular_strict
-- name    : BOLDSelect.Balance.bold_learns_static_allocation_of_regular_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:41:58.870542+00:00
-- url     : https://prove2.me/theorems/435956e9-8b3e-5b20-ae4b-2a2a62d1ceb9
-- title:
--   BOLD's sampling proportions converge a.s. to a deterministic allocation (general families)
-- statement:
--   Under the corrected hypotheses of the main theorem, BOLD's sampling proportions converge almost surely to a deterministic static allocation.
--
--   Let $M>2$ alternatives have sampling distributions $F_x=\mathrm{Fam}_x(\mu_x)$ with distinct means and a unique best alternative $x^*$. Suppose the standing parameter-space convention and Assumptions 1–3 of the source hold. Suppose further the two extra hypotheses under which the main theorem (BOLD satisfies (5)–(6) asymptotically) was proved:
--
--   1. local non-degeneracy: near every $q\in\Theta_x$ there are constants $0<\kappa\le L$ with $\kappa|v-\theta|\le|D_x(v;\theta)|\le L|v-\theta|$;
--   2. strict monotonicity: $u\mapsto D_x(u;\theta)$ is strictly increasing on the effective domain, where $D_x=\partial I_x/\partial u$.
--
--   Run BOLD (Figure 1) on independent samples with initial estimates in $\Theta$, and write $N^n_x$ for the number of samples of $x$ among the first $n$. Then there is an allocation $\alpha$ with $\alpha_x>0$ and $\sum_x\alpha_x=1$ such that, almost surely,
--
--   $$
--   \lim_{n\to\infty}\frac{N^n_x}{n}=\alpha_x\qquad\text{for every }x .
--   $$
--
--   The source describes its contribution as showing that the optimal static allocation "can provably be learned" by BOLD (p. 3373). Theorems 3–4 state this as convergence of the balance statistics (12)–(13) to $1$. This theorem upgrades that to convergence of the empirical allocation itself, for general families. The limit is a single deterministic allocation: it does not depend on the sample path. It is the unique allocation at which the limiting forms of (12) and (13), evaluated at the true means, both equal $1$.
--
--   **Formalization Note** The hypotheses are those of `bold_learns_optimality_conditions_of_regular_strict` (`hReg`, `hS`; no Assumption 4). $N^n_x$ is `sampleCount`.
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

theorem bold_learns_static_allocation_of_regular_strict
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
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
