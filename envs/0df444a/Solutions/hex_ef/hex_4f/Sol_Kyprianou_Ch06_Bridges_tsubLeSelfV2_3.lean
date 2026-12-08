-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tsubLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.68449+00:00
-- url     : https://prove2.me/submissions/7d687e3a-4177-4d79-a2a6-c69f0d6acf1e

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
