-- Prove2me | solution 1 for Kyprianou.Ch05.cumulativeMonotoneReal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:00:48.144227+00:00
-- url     : https://prove2.me/submissions/47b6c438-8f39-47fd-8083-ed7a862086d1

import Mathlib
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Cumulative mass is increasing when its values are finite. -/
theorem solution (U : Measure Real) (hf : ∀ x : Real, U (Icc 0 x) < ⊤) :
    Monotone (fun x : Real => (U (Icc 0 x)).toReal) := by
  intro a b hab
  exact ENNReal.toReal_mono (hf b).ne (measure_mono (Icc_subset_Icc_right hab))
