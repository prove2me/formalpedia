-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopCoeZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:45.735582+00:00
-- url     : https://prove2.me/submissions/5bb78533-4ef6-4f58-8c72-723fff88aee9

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : ((0 : NNReal) : WithTop NNReal) ≤ ((a : NNReal) : WithTop NNReal) := by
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
