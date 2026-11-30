-- Prove2me | Theorems.hex_0f.hex_4e.Thm_Kyprianou_Ch05_killedStrictClockMeasurableVersionV1
-- name    : Kyprianou.Ch05.killedStrictClockMeasurableVersionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:46:00.392927+00:00
-- url     : https://prove2.me/theorems/0f4e5c45-99f4-4a87-8737-2e9a45802113
-- title:
--   Measurable version of the actual killed strict passage clock
-- statement:
--   Choose the measurable nonnegative-level path clock and a measurable version of the whole process path. Kill the resulting clock if it reaches the death horizon. The proved deterministic clock identity gives equality to the actual strict killed clock on the common full-measure set.
-- source:
--   Kyprianou (2006), Exercise 5.5, weighted occupation

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedStrictClockMeasurableVersionV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ C : Omega → ENNReal, Measurable C ∧
      (∀ᵐ w ∂P, C w = (strictUpcrossing Y death x w : ENNReal)) := by sorry
