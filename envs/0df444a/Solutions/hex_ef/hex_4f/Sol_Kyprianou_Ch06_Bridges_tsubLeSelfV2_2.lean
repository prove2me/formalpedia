-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tsubLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:48.432601+00:00
-- url     : https://prove2.me/submissions/43c518fa-1473-4201-b70f-da55be9a89b6

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a s : NNReal) : a - s ≤ a := by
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
