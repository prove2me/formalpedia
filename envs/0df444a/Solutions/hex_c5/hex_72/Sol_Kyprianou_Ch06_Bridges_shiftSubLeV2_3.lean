-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftSubLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.749118+00:00
-- url     : https://prove2.me/submissions/8ddbf40d-ac25-46b1-8cce-6fd48c4b5e51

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
