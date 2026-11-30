-- Prove2me | Theorems.hex_28.hex_c0.Thm_Kyprianou_Ch06_WorkerC_continuousKilledLadderIncrementRegeneration
-- name    : Kyprianou.Ch06.WorkerC.continuousKilledLadderIncrementRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:18:12.413836+00:00
-- url     : https://prove2.me/theorems/28c05f4d-c105-591d-bd73-ffd5f98620f4
-- title:
--   Joint killed continuous ladder increment regeneration on surviving paths
-- statement:
--   At a finite continuous-clock inverse epoch, the next surviving bivariate ladder increment has the original subprobability increment law and factors from all information at the epoch, including the probability of survival.
-- source:
--   Kyprianou (2006), Theorem 6.10, continuous killed ladder process.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousKilledLadderIncrementRegeneration {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s t : NNReal) (D : Set Omega)
    (hD : @MeasurableSet Omega (InformationAtStop F (fun w => inverseLocalTime L s w)) D)
    (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
    let ladder : NNReal → Omega → NNReal × NNReal := fun r w =>
      ((inverseLocalTime L r w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
    P {w | inverseLocalTime L (s+t) w ≠ ⊤ ∧ w ∈ D ∧
      ladder (s+t) w - ladder s w ∈ B} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D} *
        P {w | inverseLocalTime L t w ≠ ⊤ ∧ ladder t w ∈ B} := by
  sorry
