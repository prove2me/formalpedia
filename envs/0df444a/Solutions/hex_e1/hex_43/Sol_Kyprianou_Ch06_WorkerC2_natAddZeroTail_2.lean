-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.natAddZeroTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:13.585977+00:00
-- url     : https://prove2.me/submissions/d4ce47e8-5b44-498d-97b3-94177286bec4

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : n + 0 = n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
