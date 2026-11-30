-- Prove2me | Theorems.hex_15.hex_d1.Thm_Kyprianou_Ch06_WorkerC1_generalStoppedWeightedIntegral
-- name    : Kyprianou.Ch06.WorkerC1.generalStoppedWeightedIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:01:47.555813+00:00
-- url     : https://prove2.me/theorems/15d1a972-80c9-5347-97f3-97bf4bd0077a
-- title:
--   Weighted stopped fresh-path integral factorisation
-- statement:
--   At an extended stopping time, on a stopped event restricted to finite stopping, the integral of a measurable function of the stopped mark times a measurable function of the fresh path factors into the stopped-mark integral and the original fresh-path expectation.
-- source:
--   Stopped product law and product integral factorisation.

import Mathlib
import Theorems.hex_ce.hex_d3.Thm_Kyprianou_Ch06_WorkerC1_generalStoppedMarkedProduct
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.generalStoppedWeightedIntegral
    {Omega B : Type} [MeasurableSpace Omega] [MeasurableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (E : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] E →
      P {w | w ∈ E ∧ (∀ i, X (s+times i) w-X s w ∈ A i)} =
        P E * P {w | ∀ i, X (times i) w ∈ A i})
    (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
    (t : Omega → NNReal) (ht : ∀ w, tau w ≠ ⊤ → tau w = (t w : WithTop NNReal))
    (A : Set Omega) (hA : ∀ s : NNReal, MeasurableSet[F s]
      (A ∩ {w | tau w ≤ (s : WithTop NNReal)}))
    (I : Omega → B) (hI : Measurable I)
    (hStopped : ∀ C : Set B, MeasurableSet C → ∀ s : NNReal,
      MeasurableSet[F s] (I ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)}))
    (f : B → Real) (g : (NNReal → Real) → Real) (hf : Measurable f) (hg : Measurable g) :
    let D := A ∩ {w | tau w ≠ ⊤}
    let Y := fun w u => X (t w + u) w - X (t w) w
    (∫ w in D, f (I w) * g (Y w) ∂P) =
      (∫ w in D, f (I w) ∂P) * (∫ w, g (fun u => X u w) ∂P) := by
  sorry
