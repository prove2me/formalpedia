-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalMulV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:09:11.81276+00:00
-- url     : https://prove2.me/submissions/202f6d6f-7514-44cc-85f7-33d06e4a70bb

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (q s t : Real) :
    ENNReal.ofReal (Real.exp (-q * (s + t))) =
      ENNReal.ofReal (Real.exp (-q * s)) * ENNReal.ofReal (Real.exp (-q * t)) := by
  have h : -q * (s + t) = (-q * s) + (-q * t) := by ring
  rw [h, Real.exp_add]
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
