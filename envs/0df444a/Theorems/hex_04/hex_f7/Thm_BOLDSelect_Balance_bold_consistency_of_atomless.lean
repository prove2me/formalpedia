-- Prove2me | Theorems.hex_04.hex_f7.Thm_BOLDSelect_Balance_bold_consistency_of_atomless
-- name    : BOLDSelect.Balance.bold_consistency_of_atomless
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:59:15.811996+00:00
-- url     : https://prove2.me/theorems/04f7fbfe-68b4-5637-ac02-96498ca1c92c
-- title:
--   Theorem 1 for continuous sampling distributions: consistency under Assumptions 1-3
-- statement:
--   Theorem 1 of the source in its continuous setting: under Assumptions 1–3 and atomless sampling distributions, BOLD samples every alternative infinitely often, almost surely.
--
--   Let $M>2$ alternatives have sampling distributions $F_x=\mathrm{Fam}_x(\mu_x)$ with pairwise distinct means. Suppose the standing parameter-space convention and Assumptions 1–3 of the source hold. Suppose also that every $F_x$ is continuous, in the sense that $F_x(\{c\})=0$ for all $c\in\mathbb R$, and that the initial estimates are generic: $\theta^0_y\ne\mu_x$ whenever $x\ne y$. Run BOLD (Figure 1) on independent samples, with $N^n_x$ the number of samples of $x$ among the first $n$. Then, almost surely,
--
--   $$
--   N^n_x\to\infty\qquad\text{for every }x .
--   $$
--
--   This is Theorem 1 of the source (p. 3374, "Let Assumptions 1–3 hold. Under the BOLD algorithm, $N^n_x\to\infty$ for all $x$") for continuous sampling distributions. Its proof uses the source's remark on Assumption 3 (p. 3374): Assumption 3 is "mainly needed for the pathological situation where $\mu_x=\theta^n_y$ for $x\ne y$, which cannot happen with non-zero probability when the sampling distributions are continuous". No regularity beyond Assumptions 1–3 is required, unlike the general-family version `bold_consistency_of_regular`, which needs local non-degeneracy to exclude that situation.
--
--   **Formalization Note** Continuity of $F_x$ is formalised as atomlessness. The genericity of $\theta^0$ excludes the deterministic version of the same pathology at $N^n_z=0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 1 and its proof discussion, p. 3374; discussion of Assumption 3, p. 3374 ('cannot happen with non-zero probability when the sampling distributions are continuous').

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_consistency_of_atomless
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hatom : ∀ x c, Fam x (μ x) {c} = 0)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (hθ0' : ∀ x y, x ≠ y → θ0 y ≠ μ x)
    (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop := by sorry

end BOLDSelect.Balance
