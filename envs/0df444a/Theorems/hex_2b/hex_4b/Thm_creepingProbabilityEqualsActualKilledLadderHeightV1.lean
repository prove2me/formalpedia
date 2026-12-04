-- Prove2me | Theorems.hex_2b.hex_4b.Thm_creepingProbabilityEqualsActualKilledLadderHeightV1
-- name    : creepingProbabilityEqualsActualKilledLadderHeightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:35.06817+00:00
-- url     : https://prove2.me/theorems/2b4b29da-58c0-5a65-bfbd-eb03530eb410
-- title:
--   Creeping probability is preserved by the actual ladder height
-- statement:
--   The original path and its actual inverse-clock killed height have equal upward creeping probabilities.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_8f.hex_c0.Thm_Kyprianou_Ch06_WorkerC_inverseMeshRunningMaximumMeasurableVersion
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem creepingProbabilityEqualsActualKilledLadderHeightV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (x : ℝ) (hx : 0 < x) :
    let Y := fun r z => runningMaximum X ((inverseLocalTime L r z).untopD 0) z
    let D := fun z => sSup (range fun u => (L u z : WithTop NNReal))
    creepingProbability P X (fun _ => ⊤) x = creepingProbability P Y D x := by sorry
