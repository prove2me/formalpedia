-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.suffixAddRightComm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:39:28.294139+00:00
-- url     : https://prove2.me/submissions/ea94fdd4-1e36-46a0-ba1d-95b63e0abf86

import Mathlib
set_option autoImplicit false
theorem solution (j i : Nat) : j + 1 + i = j + i + 1 := by
  omega
