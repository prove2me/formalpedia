-- Prove2me | Theorems.hex_39.hex_10.Thm_Kyprianou_Ch05_measurableUniversalMonotoneLeftEvaluationV1
-- name    : Kyprianou.Ch05.measurableUniversalMonotoneLeftEvaluationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:36:21.1567+00:00
-- url     : https://prove2.me/theorems/39104da8-5e07-4957-8190-6a8025aa8c0e
-- title:
--   Joint measurable universal left evaluation on monotone right-continuous paths
-- statement:
--   There exists a jointly measurable path and time evaluation that agrees with the left limit at every strictly positive time on every monotone right-continuous real path.
-- source:
--   Kyprianou (2006), Chapter 5, marked passage path functionals.

import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.measurableUniversalMonotoneLeftEvaluationV1
    : ∃ L : (NNReal → ℝ) × NNReal → ℝ, Measurable L ∧
      ∀ (f : NNReal → ℝ), Monotone f →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ t : NNReal, 0 < t → L (f,t) = Function.leftLim f t := by sorry
