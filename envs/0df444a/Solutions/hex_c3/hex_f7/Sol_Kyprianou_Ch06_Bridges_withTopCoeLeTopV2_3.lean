-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopCoeLeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:50.654819+00:00
-- url     : https://prove2.me/submissions/7941bbd2-bae5-47bb-9a59-154f1ae275e0

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : ((a : NNReal) : WithTop NNReal) ≤ ⊤ := by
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
