-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.TailCoeLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:12.611594+00:00
-- url     : https://prove2.me/submissions/ccacba92-4cc6-43d1-be7b-450b2702931d

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false
theorem solution
    (s : NNReal) : (s : WithTop NNReal) < ⊤ := by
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
