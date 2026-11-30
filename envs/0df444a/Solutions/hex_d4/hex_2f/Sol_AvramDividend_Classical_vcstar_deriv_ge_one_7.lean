-- Prove2me | solution 7 for AvramDividend.Classical.vcstar_deriv_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-24T14:22:31.039933+00:00
-- url     : https://prove2.me/submissions/ec09a51e-f6be-4cea-83a1-b5feeac3e57b

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_8d.hex_72.Thm_AvramDividend_Classical_scaleFunction_tilted_positive_monotone
import Theorems.hex_31.hex_0b.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_standing
import Theorems.hex_36.hex_de.Thm_AvramDividend_Classical_vcstar_deriv_ge_one_of_scale_C1_tilt

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- Global candidate-value derivative lower bound from Standing C1 and Esscher tilt. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ∀ x : ℝ, 0 < x →
      DifferentiableAt ℝ (vcstar W) x ∧ 1 ≤ deriv (vcstar W) x := by
  obtain ⟨_, φ, hφ, htilt⟩ :=
    scaleFunction_tilted_positive_monotone X hX q hq W hW
  have hreg : ContDiffOn ℝ 1 W (Ioi (0 : ℝ)) :=
    scaleFunction_contDiff_one_of_standing X hX q hq W hW
  exact vcstar_deriv_ge_one_of_scale_C1_tilt
    X hX q hq W hW hreg ⟨φ, hφ, htilt⟩
