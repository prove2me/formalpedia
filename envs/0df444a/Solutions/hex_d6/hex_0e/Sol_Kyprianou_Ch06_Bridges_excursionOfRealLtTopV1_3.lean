-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.excursionOfRealLtTopV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:02.66084+00:00
-- url     : https://prove2.me/submissions/e399fc04-265f-4e67-a4d7-ec18aa794f88

import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution (q : Real) : ENNReal.ofReal q < Top.top := by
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
