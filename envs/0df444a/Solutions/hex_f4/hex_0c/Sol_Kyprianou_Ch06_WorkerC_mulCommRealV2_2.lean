-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.mulCommRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:05.133925+00:00
-- url     : https://prove2.me/submissions/937471f6-7af6-4e96-9adb-7415ff2b5e8a

import Mathlib
set_option autoImplicit false
theorem solution
    (a b : Real) : a * b = b * a := by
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
