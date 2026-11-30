-- Prove2me | Theorems.hex_10.hex_1e.Thm_Kyprianou_Ch06_WorkerC_boundedSupremumZeroOrFiniteClock
-- name    : Kyprianou.Ch06.WorkerC.boundedSupremumZeroOrFiniteClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:52:30.076182+00:00
-- url     : https://prove2.me/theorems/101e5a6f-3390-5404-8531-94bb3cd611a6
-- title:
--   Bounded supremum implies a zero process or finite maximum-clock lifetime
-- statement:
--   If the real Lévy process almost surely has bounded supremum, then it is almost surely identically zero or its admissible local time has finite total lifetime almost surely.
-- source:
--   Kyprianou (2006), Theorem 6.10, bounded supremum case.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Under bounded supremum, a nonzero Lévy process has finite clock lifetime. -/

theorem Kyprianou.Ch06.WorkerC.boundedSupremumZeroOrFiniteClock {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w-X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hb : P {w | BddAbove (range (fun t => X t w))} = 1) :
    (∀ᵐ w ∂P, ∀ t, X t w = 0) ∨
      (∀ᵐ w ∂P, sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ) ≠ ⊤) := by
  sorry
