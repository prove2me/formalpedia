-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionOfRealLtTopV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:35:03.080472+00:00
-- url     : https://prove2.me/submissions/f1922f69-f48e-4d7c-be2e-a6a3f86ee012

import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (q : Real) : ENNReal.ofReal q < Top.top := by
  exact ENNReal.ofReal_lt_top
