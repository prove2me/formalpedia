-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.powSuccDiscountStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:16.487477+00:00
-- url     : https://prove2.me/submissions/bd151509-8d8b-476a-a816-73c2d2b1128a

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) (n : Nat) : a ^ (n + 1) = a ^ n * a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
