-- Prove2me | solution 1 for PeskirShiryaev.SharpInequalities.submartingale_logarithmic_maximal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:12:14.640059+00:00
-- url     : https://prove2.me/submissions/74556760-68b8-409f-ba90-7052d2df40e3

import Theorems.hex_04.hex_88.Thm_PeskirShiryaev_SharpInequalities_logarithmic_maximal_bound
import Theorems.hex_2a.hex_da.Thm_PeskirShiryaev_SharpInequalities_sharp_plain
import Theorems.hex_1b.hex_d5.Thm_PeskirShiryaev_SharpInequalities_sharp_plus
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open PeskirShiryaev.SharpInequalities

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hX : IsUICadlagSubmartingale P ℱ X x) (k : LogCost) (c : ℝ) (hc : 1 < c) :
    (∃ Y : Ω → ℝ, AEMeasurable Y P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (Y ω))) ∧
      fullMaximumExpectation P X ≤ (boundConstant k x c : EReal) +
        (c : EReal) * costExpectation P k Y) ∧
    (∃ (Q : Measure (ℝ≥0 → ℝ))
      (𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (L : (ℝ≥0 → ℝ) → ℝ),
      IsProbabilityMeasure Q ∧ IsUICadlagSubmartingale Q 𝒢 Z x ∧
      AEMeasurable L Q ∧ (∀ᵐ ω ∂Q, Tendsto (fun t => Z t ω) atTop (𝓝 (L ω))) ∧
      costExpectation Q k L < ⊤ ∧
      fullMaximumExpectation Q Z = (boundConstant k x c : EReal) +
        (c : EReal) * costExpectation Q k L) := by
  refine ⟨logarithmic_maximal_bound P ℱ X x hx hX k c hc, ?_⟩
  cases k
  · exact sharp_plain x c hx hc
  · exact sharp_plus x c hx hc
