-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.oneMulMarkHead
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:16.425371+00:00
-- url     : https://prove2.me/submissions/f3787b6b-be63-41d0-b35f-061881faf436

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : 1 * a = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
