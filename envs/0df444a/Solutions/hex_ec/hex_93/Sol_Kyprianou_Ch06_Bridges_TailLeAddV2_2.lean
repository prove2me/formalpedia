-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:48.413505+00:00
-- url     : https://prove2.me/submissions/68c1953e-3f6d-4cde-822f-498ac7ee8817

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (a s : NNReal) : a ≤ a + s := by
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
