-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.diracEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:03.590926+00:00
-- url     : https://prove2.me/submissions/2b938779-748f-4bc2-8e98-c99953b3ba38

import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (a : α) : (MeasureTheory.Measure.dirac a) ∅ = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
