-- Prove2me | solution 3 for AvramDividend.Classical.firstRecord_finite_discount_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:30.324991+00:00
-- url     : https://prove2.me/submissions/7b51b657-930d-4f9b-9916-be9f2d550dec

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ENNReal.Basic

open MeasureTheory
open scoped NNReal ENNReal
theorem solution (q ε : ℝ) :
    Measurable (fun t : ℝ≥0 =>
      ENNReal.ofReal (ε * Real.exp (-(q * (t : ℝ))))) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
