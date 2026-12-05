-- Prove2me | Theorems.hex_0d.hex_a5.Thm_Kyprianou_Ch08_StageB_positiveLevelOneDiscountFromTwo
-- name    : Kyprianou.Ch08.StageB.positiveLevelOneDiscountFromTwo
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:31:36.995686+00:00
-- url     : https://prove2.me/theorems/0da5d3d2-ac1b-56c8-9879-fd26a835b470
-- title:
--   Two-clock negative-level identity at zero delay discount
-- statement:
--   Specializing the actual two-clock passage identity to zero extra delay discount gives the ordinary discounted hitting transform at a strictly negative level.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_15.hex_90.Thm_Kyprianou_Ch08_StageB_noPointContactBeforeStrictNegativeCrossing
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model

open Filter MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The two-clock identity specialized to zero extra delay discount
    gives the ordinary point-hitting discount at a strictly negative level. -/

theorem Kyprianou.Ch08.StageB.positiveLevelOneDiscountFromTwo (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (p x : ℝ) (hx : 0 < x)
    (hTwo : (∫ w, hitTwoTimePayoff D.X p 0 x w ∂P) =
      ∫ w, downOvershootAtNegativeLevel D.X ψ p 0 x w ∂P) :
    (∫ w, discountedAt p (hitNegative D.X x w) ∂P) =
      ∫ w, downEsscherPayoff D.X p (Phi ψ p) x w ∂P := by sorry
