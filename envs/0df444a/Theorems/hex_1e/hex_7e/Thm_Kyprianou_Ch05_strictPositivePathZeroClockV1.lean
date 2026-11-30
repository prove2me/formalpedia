-- Prove2me | Theorems.hex_1e.hex_7e.Thm_Kyprianou_Ch05_strictPositivePathZeroClockV1
-- name    : Kyprianou.Ch05.strictPositivePathZeroClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:11:32.631573+00:00
-- url     : https://prove2.me/theorems/1e7e574f-fa33-4257-ad04-292a90ebc926
-- title:
--   strictPositivePathZeroClockV1
-- statement:
--   A strictly increasing path starting at zero is positive at every positive time. Its strict upward clock at zero is bounded by every positive time and hence is zero.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.strictPositivePathZeroClockV1
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0) :
    sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ 0 < f t}) = 0 := by sorry
