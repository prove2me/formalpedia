-- Prove2me | Theorems.hex_35.hex_d5.Thm_Kyprianou_Ch06_WorkerC_markedContactPrefixRegeneration
-- name    : Kyprianou.Ch06.WorkerC.markedContactPrefixRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:48:35.352795+00:00
-- url     : https://prove2.me/theorems/35d5d67c-1b99-510f-93ea-56042a44a47e
-- title:
--   Killed chronological contact increments regenerate from every finite prefix
-- statement:
--   For an admissible marked local time, the survival-weighted chronological contact increment after any contact index factors from every measurable event of the finite preceding time-height prefix. Zero-length increments are included.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Theorems.hex_d5.hex_67.Thm_Kyprianou_Ch06_WorkerC_stoppedRealEvaluationComplete
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Killed chronological contact increments regenerate independently of the
entire finite contact prefix, including the zero-length increment. -/

theorem Kyprianou.Ch06.WorkerC.markedContactPrefixRegeneration {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y : Nat → Omega → NNReal × NNReal := fun n w =>
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    ∀ (n k : Nat) (D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))),
      MeasurableSet D → ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D ∧
        Y (n+k) w - Y n w ∈ B} =
      P {w | T n w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D} *
        P {w | T k w ≠ ⊤ ∧ Y k w ∈ B} := by
  sorry
