-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopCoeZeroLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:49.009425+00:00
-- url     : https://prove2.me/submissions/08323378-d7bc-4e6d-bfe5-3447d2f7add2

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
