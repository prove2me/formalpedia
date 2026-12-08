-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.addMulExpandMeasure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:30.156435+00:00
-- url     : https://prove2.me/submissions/5a097349-2ef2-4097-b726-cd6d92f75869

import Mathlib
set_option autoImplicit false
theorem solution (a b p : Real) : (a + b) * p = a * p + b * p := by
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
