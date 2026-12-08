-- Prove2me | solution 1 for BOLDSelect.Balance.bold_normal_expected_allocation_tendsto_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:02:24.313196+00:00
-- url     : https://prove2.me/submissions/bc3eb7dc-b745-4c69-910c-4a4026bd660a

import Theorems.hex_aa.hex_dd.Thm_BOLDSelect_Balance_expected_proportion_tendsto_of_ae
import Theorems.hex_f2.hex_ef.Thm_BOLDSelect_Balance_bold_learns_normal_optimal_allocation

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ) ∧
      (∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y)) ∧
      ∀ x : Fin M,
        Tendsto (fun n => ∫ ω, (sampleCount (fun m => X m ω) n x : ℝ) / n ∂P) atTop
          (𝓝 (α x)) := by
  obtain ⟨α, h1, h2, h3, h4, h5⟩ := bold_learns_normal_optimal_allocation hM P Fam s hs hFam μ hμ
    xstar hxstar W hW θ0 X hX
  exact ⟨α, h1, h2, h3, h4, fun x => expected_proportion_tendsto_of_ae P X hXm α h5 x⟩
