-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftAddZeroGeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:47.791537+00:00
-- url     : https://prove2.me/submissions/1dfdb5a7-0328-4453-a1b0-cd9f213de69a

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : a ≤ a + 0 := by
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
