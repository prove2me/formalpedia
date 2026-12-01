-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:11:29.418167+00:00
-- url     : https://prove2.me/submissions/ecf62b80-beee-4c1f-9ed5-bd606c5407cf

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (q t : Real) :
    ENNReal.ofReal (Real.exp (-q * t)) ≠ ⊤ := by
  exact ENNReal.ofReal_ne_top
