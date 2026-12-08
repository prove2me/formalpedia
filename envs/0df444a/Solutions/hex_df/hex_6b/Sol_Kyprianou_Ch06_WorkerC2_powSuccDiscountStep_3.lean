-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC2.powSuccDiscountStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:30.294486+00:00
-- url     : https://prove2.me/submissions/3437a4ef-dd51-412a-9466-8ad79f79341f

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) (n : Nat) : a ^ (n + 1) = a ^ n * a := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
