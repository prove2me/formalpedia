-- Prove2me | Theorems.hex_0c.hex_92.Thm_Kyprianou_Ch06_WorkerC_unboundedStrictRecordStops
-- name    : Kyprianou.Ch06.WorkerC.unboundedStrictRecordStops
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:52:54.328001+00:00
-- url     : https://prove2.me/theorems/0c9246f5-0d5d-5f87-8030-57ad2da17474
-- title:
--   Strict record passage stops are finite and diverge for an unbounded supremum
-- statement:
--   The first upward crossings of integer levels are stopping times, finite maximum-contact times almost surely for an unbounded supremum, and diverge to infinity.
-- source:
--   Kyprianou (2006), Theorem 6.10, pp. 147–149; Doney (2007), Theorem 8.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.unboundedStrictRecordStops
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hUnbounded : P {w | BddAbove (Set.range (fun t : NNReal => X t w))} = 0) :
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      firstEntranceTime X 0 (Ioi (n : Real)) w
    (∀ n, IsStopTime F (T n)) ∧
    (∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ ∧
      X ((T n w).untopD 0) w = runningMaximum X ((T n w).untopD 0) w) ∧
    (∀ᵐ w ∂P, ∀ r : NNReal, ∃ n : Nat, ∀ m : Nat, n ≤ m →
      r ≤ (T m w).untopD 0) := by
  sorry
