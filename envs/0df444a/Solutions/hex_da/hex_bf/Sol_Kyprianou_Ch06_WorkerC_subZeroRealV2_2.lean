-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.subZeroRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:13.68948+00:00
-- url     : https://prove2.me/submissions/4a96f0e3-fee2-4d31-a6ec-dd29def97633

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : a - 0 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
