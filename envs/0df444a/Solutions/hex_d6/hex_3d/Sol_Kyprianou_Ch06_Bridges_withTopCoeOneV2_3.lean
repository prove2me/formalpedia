-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopCoeOneV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:30.773143+00:00
-- url     : https://prove2.me/submissions/927c2d0f-724e-4fcf-ab76-a50a8026114d

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution : ((1 : NNReal) : WithTop NNReal) = 1 := by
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
