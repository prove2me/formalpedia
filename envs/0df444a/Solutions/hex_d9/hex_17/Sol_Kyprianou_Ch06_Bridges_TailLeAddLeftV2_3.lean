-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.TailLeAddLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.8687+00:00
-- url     : https://prove2.me/submissions/21f36dd8-8f25-45c0-84e7-0dd1dd8c9f02

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (a s : NNReal) : s ≤ a + s := by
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
