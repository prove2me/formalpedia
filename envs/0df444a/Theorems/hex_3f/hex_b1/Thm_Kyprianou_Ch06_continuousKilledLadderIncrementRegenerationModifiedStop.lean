-- Prove2me | Theorems.hex_3f.hex_b1.Thm_Kyprianou_Ch06_continuousKilledLadderIncrementRegenerationModifiedStop
-- name    : Kyprianou.Ch06.continuousKilledLadderIncrementRegenerationModifiedStop
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:02:05.963287+00:00
-- url     : https://prove2.me/theorems/3fb1c46f-f196-5fe8-a367-b94943bb8616
-- title:
--   Killed ladder regeneration at a stopping-time modification
-- statement:
--   For a continuous admissible maximum clock, the killed bivariate increment regenerates at any stopping-time modification of the inverse level, against events in its stopped information.
-- source:
--   Kyprianou (2006), Chapter 6

import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_c5.hex_ee.Thm_Kyprianou_Ch06_WorkerC_measurableInverseEvaluation
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

namespace Kyprianou.Ch06
theorem continuousKilledLadderIncrementRegenerationModifiedStop {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s t : NNReal) (U : Omega → WithTop NNReal) (hU : IsStopTime F U)
    (hEq : U =ᵐ[P] fun w => inverseLocalTime L s w)
    (D : Set Omega)
    (hD : @MeasurableSet Omega (InformationAtStop F U) D)
    (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
    let ladder : NNReal → Omega → NNReal × NNReal := fun r w =>
      ((inverseLocalTime L r w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
    P {w | inverseLocalTime L (s+t) w ≠ ⊤ ∧ w ∈ D ∧
      ladder (s+t) w - ladder s w ∈ B} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D} *
        P {w | inverseLocalTime L t w ≠ ⊤ ∧ ladder t w ∈ B} := by
  sorry
end Kyprianou.Ch06
