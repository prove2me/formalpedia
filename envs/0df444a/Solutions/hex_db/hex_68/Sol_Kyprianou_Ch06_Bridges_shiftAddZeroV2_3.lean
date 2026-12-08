-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:07.549494+00:00
-- url     : https://prove2.me/submissions/d08639c1-94aa-4553-b3d2-32bd3532d5f4

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : s + 0 = s := by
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
