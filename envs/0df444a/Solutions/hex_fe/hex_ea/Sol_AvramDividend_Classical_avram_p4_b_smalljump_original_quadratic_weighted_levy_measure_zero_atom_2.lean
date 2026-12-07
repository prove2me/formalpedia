-- Prove2me | solution 2 for AvramDividend.Classical.avram_p4_b_smalljump_original_quadratic_weighted_levy_measure_zero_atom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:43:18.167591+00:00
-- url     : https://prove2.me/submissions/abfc2987-0a9e-4382-bd45-e9f34ba571b1

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) :
    (X.ν.withDensity (fun z : ℝ => ENNReal.ofReal (z ^ 2)))
      ({0} : Set ℝ) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
