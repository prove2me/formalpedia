-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopCoeZeroLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:01.055899+00:00
-- url     : https://prove2.me/submissions/c97b53b4-cbb3-4c07-9847-3b81df23c4f5

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution : ((0 : NNReal) : WithTop NNReal) < ⊤ := by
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
