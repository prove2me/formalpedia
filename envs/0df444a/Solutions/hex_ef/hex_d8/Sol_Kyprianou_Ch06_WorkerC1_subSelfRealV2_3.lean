-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.subSelfRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.636591+00:00
-- url     : https://prove2.me/submissions/774735f0-a98e-47f9-bc49-3378d66b6a4c

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : a - a = 0 := by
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
