-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftZeroAddGeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.687603+00:00
-- url     : https://prove2.me/submissions/ec8a322c-66e5-4ada-81d2-bc5a0b4d14a9

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : a ≤ 0 + a := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
