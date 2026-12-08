-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftSubLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:48.062644+00:00
-- url     : https://prove2.me/submissions/301658f3-423f-4a61-8237-810f5e1dc608

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a b : NNReal) : a - b ≤ a := by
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
