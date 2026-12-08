-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.suffixAddRightComm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:05.094928+00:00
-- url     : https://prove2.me/submissions/d24138ae-c927-4028-8893-f1567688fd80

import Mathlib
set_option autoImplicit false
theorem solution (j i : Nat) : j + 1 + i = j + i + 1 := by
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
