-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.diracUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:30.64232+00:00
-- url     : https://prove2.me/submissions/92dd66dd-ded2-41be-b0a2-c63483346bfe

import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory
set_option autoImplicit false
theorem solution
    (α : Type) [MeasurableSpace α] (a : α) :
    Measure.dirac a Set.univ = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
