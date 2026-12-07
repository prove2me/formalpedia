-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.subAddCancelDiff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:26.148633+00:00
-- url     : https://prove2.me/submissions/088dd72c-9d88-4cc2-bc3c-6357dc8fdfa9

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a + b - b = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
