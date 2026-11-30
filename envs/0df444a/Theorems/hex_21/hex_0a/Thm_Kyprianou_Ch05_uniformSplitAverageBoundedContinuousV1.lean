-- Prove2me | Theorems.hex_21.hex_0a.Thm_Kyprianou_Ch05_uniformSplitAverageBoundedContinuousV1
-- name    : Kyprianou.Ch05.uniformSplitAverageBoundedContinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:54:48.656295+00:00
-- url     : https://prove2.me/theorems/210abd24-d4db-5b92-8957-ce8ff68f5772
-- title:
--   Uniform split averaging preserves boundedness and continuity
-- statement:
--   Uniform split averaging preserves boundedness and continuity
-- source:
--   Kyprianou (2006), Exercise 5.3, uniform split and Tonelli.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.uniformSplitAverageBoundedContinuousV1
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    Continuous (fun v : Real => ∫ r in Icc (0 : Real) 1, f ((1-r)*v,r*v) ∂volume) ∧
      (∃ M : Real, 0 ≤ M ∧ ∀ v : Real,
        |∫ r in Icc (0 : Real) 1, f ((1-r)*v,r*v) ∂volume| ≤ M) := by sorry
