-- Prove2me | solution 1 for AvramDividend.Classical.generator_residual_continuousOn_compact_of_standing_bv_C2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-08T09:16:09.955957+00:00
-- url     : https://prove2.me/submissions/d0bace88-5fa5-44c6-af43-8e565f8537fc

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_a5.hex_ee.Thm_AvramDividend_Classical_scaleFunction_generatorJump_continuousOn_compact_of_standing_bv
import Theorems.hex_d1.hex_49.Thm_AvramDividend_Classical_generator_residual_continuousOn_compact_of_C2_jump_continuity

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hX : X.Standing) (hbv : X.BoundedVariation)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a l u : ℝ) (hl : 0 < l) (hlu : l < u) (hu : u < a)
    (hC2 : ContDiffOn ℝ 2 W (Ioo 0 a)) :
    ContinuousOn
      (fun x : ℝ => X.generator W x - q * W x)
      (Icc l u) := by
  exact generator_residual_continuousOn_compact_of_C2_jump_continuity
    X q W a l u hl hlu hu hC2
    (scaleFunction_generatorJump_continuousOn_compact_of_standing_bv
      X hX hbv q W hW a l u hl hlu hu hC2)
