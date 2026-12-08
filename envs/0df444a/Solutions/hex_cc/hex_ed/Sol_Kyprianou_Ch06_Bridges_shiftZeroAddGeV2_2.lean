-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftZeroAddGeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:47.969033+00:00
-- url     : https://prove2.me/submissions/a8715d41-cc40-4d0f-a040-be08c1ef8921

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
