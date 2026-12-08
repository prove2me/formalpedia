-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.excursionOfRealLtTopV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:49.437757+00:00
-- url     : https://prove2.me/submissions/672205c6-fdf6-4484-84ff-03f1c891c4b5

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
