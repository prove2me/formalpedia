-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailCoeLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:49.33389+00:00
-- url     : https://prove2.me/submissions/37559b35-0ae8-479f-b817-a019c7c4ba72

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
