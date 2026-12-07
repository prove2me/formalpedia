-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.ofRealExpZeroEqOne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:35.861973+00:00
-- url     : https://prove2.me/submissions/92a6eb73-f947-450c-9f70-318f45ac05f1

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution : ENNReal.ofReal (Real.exp 0) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
