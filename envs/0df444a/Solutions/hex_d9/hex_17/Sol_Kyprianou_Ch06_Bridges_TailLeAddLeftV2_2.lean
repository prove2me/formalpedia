-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailLeAddLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:48.259041+00:00
-- url     : https://prove2.me/submissions/74bc611e-db6f-4e4c-b790-ce2a7fd32c2c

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
