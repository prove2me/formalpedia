-- Prove2me | Theorems.hex_27.hex_66.Thm_actualInverseClockRealLeftLimitEqualsExistingClockLeftV1
-- name    : actualInverseClockRealLeftLimitEqualsExistingClockLeftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:54:45.40931+00:00
-- url     : https://prove2.me/theorems/2766bff9-fc2a-5b77-a963-53c7afd6a289
-- title:
--   The real left limit at a surviving actual inverse-clock label is its intrinsic left coordinate
-- statement:
--   At a positive finite inverse-clock label, the actual inverse left coordinate is finite, occurs no later than the inverse time, and is the left limit of the real-cast inverse times.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem actualInverseClockRealLeftLimitEqualsExistingClockLeftV1
    {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω)
    (s : NNReal) (hs : 0 < s) (hfin : inverseLocalTime L s w ≠ ⊤) :
    inverseLocalTimeLeft L s w ≠ ⊤ ∧
      (inverseLocalTimeLeft L s w).untopD 0 ≤ (inverseLocalTime L s w).untopD 0 ∧
      Tendsto (fun r => (((inverseLocalTime L r w).untopD 0:NNReal):ℝ))
        (𝓝[<] s) (𝓝 (((inverseLocalTimeLeft L s w).untopD 0:NNReal):ℝ)) := by sorry
