-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC2.oneMulMarkHead
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.341666+00:00
-- url     : https://prove2.me/submissions/dbaeff9f-080a-42b0-b207-d995d7e9a26b

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : 1 * a = a := by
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
