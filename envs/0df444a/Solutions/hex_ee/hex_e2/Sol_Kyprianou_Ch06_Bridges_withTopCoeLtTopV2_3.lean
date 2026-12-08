-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopCoeLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:08.846334+00:00
-- url     : https://prove2.me/submissions/3df8cd83-b34d-49a9-80a3-3e60ee452bcd

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : (s : WithTop NNReal) < ⊤ := by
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
