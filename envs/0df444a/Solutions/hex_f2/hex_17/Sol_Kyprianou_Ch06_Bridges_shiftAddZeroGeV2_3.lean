-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftAddZeroGeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.543633+00:00
-- url     : https://prove2.me/submissions/b09793d9-bc26-47ef-bf1f-4cae8c6e5840

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : a ≤ a + 0 := by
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
