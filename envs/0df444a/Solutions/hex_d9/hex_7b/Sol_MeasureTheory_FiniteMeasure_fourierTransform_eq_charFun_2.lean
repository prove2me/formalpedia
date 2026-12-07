-- Prove2me | solution 2 for MeasureTheory.FiniteMeasure.fourierTransform_eq_charFun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:26.335629+00:00
-- url     : https://prove2.me/submissions/8a81db85-e160-4d39-a333-43a203d175c2

import Mathlib
import Definitions.hex_c9.hex_ff.Def_LeanLevy_Probability_Characteristic
open MeasureTheory Complex ComplexConjugate MeasureTheory.FiniteMeasure
theorem solution (μ : FiniteMeasure ℝ) (ξ : ℝ) :
    fourierTransform μ ξ = charFun (μ : Measure ℝ) ξ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
