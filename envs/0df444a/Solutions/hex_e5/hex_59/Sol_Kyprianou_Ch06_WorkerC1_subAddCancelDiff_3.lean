-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.subAddCancelDiff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:04.425484+00:00
-- url     : https://prove2.me/submissions/1a04aec7-719f-41dc-b66f-1a31e3d0e66d

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a + b - b = a := by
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
