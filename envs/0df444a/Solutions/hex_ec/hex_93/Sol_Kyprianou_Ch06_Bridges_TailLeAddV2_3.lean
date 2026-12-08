-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.TailLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.906033+00:00
-- url     : https://prove2.me/submissions/1e7af1f1-a003-40fe-9924-ef6fea5afc0a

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
