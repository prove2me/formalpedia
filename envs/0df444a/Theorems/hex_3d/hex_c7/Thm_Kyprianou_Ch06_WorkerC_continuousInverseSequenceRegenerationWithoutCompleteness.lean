-- Prove2me | Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
-- name    : Kyprianou.Ch06.WorkerC.continuousInverseSequenceRegenerationWithoutCompleteness
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:04:25.002134+00:00
-- url     : https://prove2.me/theorems/3dc72707-9250-5130-ae4e-f482d9a49e01
-- title:
--   Extended inverse sequence regeneration without complete filtration
-- statement:
--   For an admissible continuous maximum clock there is a stopping-time version of each inverse level. On survival, the entire extended inverse increment sequence regenerates independently of every event in the stopped information of that version, without requiring completeness of the filtration.
-- source:
--   Kyprianou Chapter 6, inverse local-time regeneration

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_f5.hex_55.Thm_Kyprianou_Ch06_WorkerC_measurableInverseJoint
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Extended inverse-clock increments regenerate from a stopped filtration
without completeness, using a stopping-time version of the actual inverse. -/

theorem Kyprianou.Ch06.WorkerC.continuousInverseSequenceRegenerationWithoutCompleteness {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s : NNReal) :
    let R (r : NNReal) (w : Omega) := (inverseLocalTime L r w).untopD 0
    ∃ T : Omega → WithTop NNReal, IsStopTime F T ∧
      (∀ᵐ w ∂P, T w = inverseLocalTime L s w) ∧
      ∀ (D : Set Omega), @MeasurableSet Omega (InformationAtStop F T) D →
      ∀ (q : Nat → NNReal) (B : Set (Nat → WithTop NNReal)), MeasurableSet B →
        P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D ∧
          (fun n => if inverseLocalTime L (s+q n) w = ⊤ then ⊤
            else ((R (s+q n) w-R s w : NNReal) : WithTop NNReal)) ∈ B} =
          P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D} *
            P {w | (fun n => inverseLocalTime L (q n) w) ∈ B} := by
  sorry
