-- Prove2me | Theorems.hex_2e.hex_2f.Thm_completedNaturalFuturePathLawOnPastEventV1
-- name    : completedNaturalFuturePathLawOnPastEventV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:49:42.200148+00:00
-- url     : https://prove2.me/theorems/2e2f5019-05ba-5df3-bf3e-0e8b68588827
-- title:
--   Raw shifted future path law on an arbitrary completed natural past event
-- statement:
--   For a real Lévy process and its completed natural filtration, the whole shifted future path observed on an arbitrary past event has its unconditional law scaled by the probability of that event.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_a0.hex_3c.Thm_Kyprianou_Ch05_genericPiPathMeasureEqV1
import Theorems.hex_7a.hex_f0.Thm_Kyprianou_Ch07_Bridges_stationaryWholeShiftedPathLaw
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem completedNaturalFuturePathLawOnPastEventV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (s : NNReal) (D : Set Ω) (hD : MeasurableSet[F s] D) :
    (P.restrict D).map (fun w t => X (s+t) w - X s w) =
      P D • P.map (fun w t => X (s+t) w - X s w) := by sorry
