-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC.subZeroRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.536283+00:00
-- url     : https://prove2.me/submissions/d0119163-bde4-40c9-8737-fbc5b2be00e1

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : a - 0 = a := by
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
