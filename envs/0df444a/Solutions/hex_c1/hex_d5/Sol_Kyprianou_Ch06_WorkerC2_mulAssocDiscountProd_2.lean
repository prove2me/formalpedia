-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.mulAssocDiscountProd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:29.874999+00:00
-- url     : https://prove2.me/submissions/d2f49bf0-7c45-445a-bb03-4b7f17988b4e

import Mathlib
set_option autoImplicit false
theorem solution (a b c : Real) : a * b * c = a * (b * c) := by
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
