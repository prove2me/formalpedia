-- Prove2me | solution 1 for BOLDSelect.Balance.bold_converges_to_optimal_static_allocation_normal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:15:00.67791+00:00
-- url     : https://prove2.me/submissions/25cfe190-1e4e-4d94-aeeb-7e881c347171

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_f2.hex_ef.Thm_BOLDSelect_Balance_bold_learns_normal_optimal_allocation
import Theorems.hex_e7.hex_d8.Thm_BOLDSelect_Balance_normal_balance_conditions_optimal

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar →
        ∃ y, y ≠ xstar ∧
          (μ y - μ xstar) ^ 2 / (2 * ((s xstar : ℝ) / β xstar + (s y : ℝ) / β y)) ≤
          (μ x - μ xstar) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x))) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by
  obtain ⟨α, hpos, hsum, h7, h8, hlim⟩ := bold_learns_normal_optimal_allocation hM P Fam s hs hFam
    μ hμ xstar hxstar W hW θ0 X hX
  have hsr : ∀ x, 0 < (s x : ℝ) := fun x => by
    have := hs x; positivity
  exact ⟨α, hpos, hsum, fun β hβ hβ1 x hx => normal_balance_conditions_optimal μ (fun x => (s x : ℝ))
    α xstar hsr hxstar hpos hsum h7 h8 β hβ hβ1 x hx, hlim⟩


