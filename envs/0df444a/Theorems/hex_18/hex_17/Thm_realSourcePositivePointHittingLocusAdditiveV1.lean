-- Prove2me | Theorems.hex_18.hex_17.Thm_realSourcePositivePointHittingLocusAdditiveV1
-- name    : realSourcePositivePointHittingLocusAdditiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:48:05.330927+00:00
-- url     : https://prove2.me/theorems/1817761b-ebeb-5d4b-a1bd-f906cb2a8c76
-- title:
--   The nonpolar point locus of a real Lévy process is additive
-- statement:
--   If each of two real levels is hit with positive probability at a strictly positive time by a real Lévy process, their sum is also hit with positive probability at a strictly positive time.
-- source:
--   Kyprianou (2006), Theorem 7.12, and Bretagnolle (1971), p. 23.

import Mathlib
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem realSourcePositivePointHittingLocusAdditiveV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) (x y : ℝ)
    (hx : 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x})
    (hy : 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = y}) :
    0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x+y} := by sorry
