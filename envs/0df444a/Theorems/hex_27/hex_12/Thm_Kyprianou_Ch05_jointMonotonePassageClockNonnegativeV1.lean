-- Prove2me | Theorems.hex_27.hex_12.Thm_Kyprianou_Ch05_jointMonotonePassageClockNonnegativeV1
-- name    : Kyprianou.Ch05.jointMonotonePassageClockNonnegativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:47:34.798653+00:00
-- url     : https://prove2.me/theorems/27129468-995d-4807-ba63-1342950f848d
-- title:
--   Joint measurable strict passage clock on nonnegative levels
-- statement:
--   Combine the jointly measurable positive-level clock with the measurable fixed zero-level clock on the measurable partition by positive level. At nonnegative levels either the positive-level result or the zero-level result applies.
-- source:
--   Kyprianou (2006), Exercise 5.5(ii), stopped product law

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.ConditionalProbability
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.jointMonotonePassageClockNonnegativeV1 :
    ∃ T : ℝ × (NNReal → ℝ) → ENNReal, Measurable T ∧
      ∀ (x : ℝ) (f : NNReal → ℝ), 0 ≤ x → Monotone f → f 0 = 0 →
        T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
          {t : NNReal | 0 < t ∧ x < f t}) := by sorry
