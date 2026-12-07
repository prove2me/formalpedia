-- Prove2me | solution 2 for AvramDividend.Classical.firstRecord_finite_discount_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:02.989896+00:00
-- url     : https://prove2.me/submissions/40e10a00-1de0-4cf9-a9ab-449fb4057280

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ENNReal.Basic

open MeasureTheory
open scoped NNReal ENNReal
theorem solution
    (q ε : ℝ) :
    Measurable (fun t : ℝ≥0 =>
      ENNReal.ofReal (ε * Real.exp (-(q * (t : ℝ))))) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
