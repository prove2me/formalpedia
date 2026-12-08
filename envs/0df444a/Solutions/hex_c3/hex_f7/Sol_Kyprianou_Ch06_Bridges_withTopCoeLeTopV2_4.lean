-- Prove2me | solution 4 for Kyprianou.Ch06.Bridges.withTopCoeLeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:27.32617+00:00
-- url     : https://prove2.me/submissions/2a65dcc7-584e-4e08-8c39-acc9c72eda55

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
