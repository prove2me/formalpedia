-- Prove2me | Theorems.hex_0a.hex_3f.Thm_Kyprianou_Ch08_StageB_translateDiscountedPositiveTimeIntegralV1
-- name    : Kyprianou.Ch08.StageB.translateDiscountedPositiveTimeIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:30:18.218871+00:00
-- url     : https://prove2.me/theorems/0a3fdb9e-2a6e-5270-939c-b547e728bd37
-- title:
--   Translate a discounted positive-time integral at a finite time
-- statement:
--   Shifting the time origin of an exponentially discounted integral on nonnegative time extracts the discount at the translation time, leaving the same integral of the shifted reward.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.translateDiscountedPositiveTimeIntegralV1 (q : ℝ) (r : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t : ℝ≥0, if r ≤ t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
        f (t-r) else 0 ∂positiveTimeLebesgue) =
      ENNReal.ofReal (Real.exp (-q * (r : ℝ))) *
        (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (s : ℝ))) * f s ∂positiveTimeLebesgue) := by sorry
