-- Prove2me | Theorems.hex_3f.hex_a9.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionLifetimeExponentialLawV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionLifetimeExponentialLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:14:26.458289+00:00
-- url     : https://prove2.me/theorems/3fa9cdc8-2a80-5160-9a63-691dc8943ea1
-- title:
--   Exponential lifetime of canonical excursion clock
-- statement:
--   The total local time has exponential survival with a nonnegative rate. The rate vanishes for an unbounded running supremum and is strictly positive for a bounded supremum unless the process is identically zero almost surely.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.canonicalExcursionLifetimeExponentialLawV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ∃ q : Real, 0 ≤ q ∧
      (∀ t : NNReal, P {w | (t : WithTop NNReal) < totalLocalTimeV2 L w} =
        ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
      (P {w | ¬ BddAbove (Set.range (fun t : NNReal => X t w))} = 1 → q = 0) ∧
      (P {w | BddAbove (Set.range (fun t : NNReal => X t w))} = 1 →
        P {w | ∀ t : NNReal, X t w = 0} ≠ 1 → 0 < q) := by
  sorry
