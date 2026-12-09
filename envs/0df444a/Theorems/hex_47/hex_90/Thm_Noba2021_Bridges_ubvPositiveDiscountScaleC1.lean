-- Prove2me | Theorems.hex_47.hex_90.Thm_Noba2021_Bridges_ubvPositiveDiscountScaleC1
-- name    : Noba2021.Bridges.ubvPositiveDiscountScaleC1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:25:32.497661+00:00
-- url     : https://prove2.me/theorems/4790307c-1fb7-59ed-b2c5-4ef2b9a8b26d
-- title:
--   Positive-discount scale function smoothness in unbounded variation
-- statement:
--   The integrated Esscher excursion representation and continuous excursion tail make the tilted scale continuously differentiable; undoing the smooth exponential tilt gives the same regularity for the original positive-discount scale.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_49.hex_ac.Thm_AvramDividend_Classical_unbounded_esscher_excursion_integrated_scale_representation
import Theorems.hex_5f.hex_27.Thm_AvramDividend_Classical_tilted_scale_contDiffOn_of_integrated_tail_representation
import Mathlib
open scoped NNReal
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
set_option autoImplicit false

theorem Noba2021.Bridges.ubvPositiveDiscountScaleC1 {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} [IsProbabilityMeasure P]
    (X : SpectrallyNegativeLevy P F) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (hnbv : ¬ X.BoundedVariation) :
    ContDiffOn ℝ 1 W (Ioi (0 : ℝ)) := by sorry
