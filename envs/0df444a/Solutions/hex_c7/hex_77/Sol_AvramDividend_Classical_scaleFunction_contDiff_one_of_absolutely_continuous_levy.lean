-- Prove2me | solution 1 for AvramDividend.Classical.scaleFunction_contDiff_one_of_absolutely_continuous_levy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-07T11:35:51.319091+00:00
-- url     : https://prove2.me/submissions/05d310e6-d020-4386-bbd5-ad06c7db30fa

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_cb.hex_0b.Thm_AvramDividend_Classical_unbounded_variation_gaussian_or_infinite_small_jump_moment
import Theorems.hex_14.hex_dc.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_gaussian
import Theorems.hex_00.hex_b5.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_infinite_variation
import Theorems.hex_bc.hex_ed.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_bv_absolutely_continuous_levy

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- The absolutely-continuous Condition33 branch reduces to one genuinely
new BV+AC renewal regularity theorem. In the unbounded-variation case,
the canonical variation dichotomy routes to the Gaussian or infinite-jump
regularity branches. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hac : X.ν ≪ volume) :
    ContDiffOn ℝ 1 W (Ioi 0) := by
  by_cases hbv : X.BoundedVariation
  · exact scaleFunction_contDiff_one_of_bv_absolutely_continuous_levy
      X hX q hq W hW hbv hac
  · rcases unbounded_variation_gaussian_or_infinite_small_jump_moment X hbv with
      hσ | hvar
    · exact scaleFunction_contDiff_one_of_gaussian X hX q hq W hW hσ
    · exact scaleFunction_contDiff_one_of_infinite_variation X hX q hq W hW hvar
