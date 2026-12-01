-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionSurvivalPositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:33:00.443901+00:00
-- url     : https://prove2.me/submissions/68b7ef13-5ad5-471d-b982-32ac8dd43eb9

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (q : Real) (s : NNReal) : 0 < ENNReal.ofReal (Real.exp (-q * (s : Real))) := by
  have h : 0 < Real.exp (-q * (s : Real)) := Real.exp_pos _
  exact ENNReal.ofReal_pos.mpr h
