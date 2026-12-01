-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.futurePathIndepLiftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:31:56.62416+00:00
-- url     : https://prove2.me/submissions/4d9de4a8-6254-4138-9477-ee2823d8997e

import Mathlib
set_option autoImplicit false
open MeasureTheory Filter
theorem solution
    {Omega OmegaExt : Type} [MeasurableSpace Omega] [MeasurableSpace OmegaExt]
    (P : MeasureTheory.Measure Omega) [MeasureTheory.IsProbabilityMeasure P]
    (Q : MeasureTheory.Measure OmegaExt) [MeasureTheory.IsProbabilityMeasure Q]
    (pi : OmegaExt → Omega) (marks : Nat → OmegaExt → NNReal)
    (X : NNReal → Omega → Real)
    (t : NNReal) (k m : Nat)
    (times : Fin k → NNReal) (A : Fin k → Set Real)
    (C : Fin m → Set NNReal) (B0 : Set Omega)
    (hB0 : MeasurableSet B0) (hC : ∀ i, MeasurableSet (C i))
    (hFut : MeasurableSet {omega : Omega | ∀ i : Fin k, X (t + times i) omega - X t omega ∈ A i})
    (hjoint : ∀ (n : Nat) (D : Fin n → Set NNReal) (B : Set Omega),
      (∀ i, MeasurableSet (D i)) → MeasurableSet B →
      Q {z | pi z ∈ B ∧ ∀ i : Fin n, marks i z ∈ D i} =
        P B * ∏ i : Fin n, Q {z | marks i z ∈ D i})
    (hbase : P {omega | omega ∈ B0 ∧ ∀ i : Fin k, X (t + times i) omega - X t omega ∈ A i} =
      P B0 * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    Q {z | pi z ∈ B0 ∧ (∀ i : Fin m, marks i z ∈ C i) ∧
        ∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ A i} =
      Q {z | pi z ∈ B0 ∧ ∀ i : Fin m, marks i z ∈ C i} *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i} := by
  have hset : {z : OmegaExt | pi z ∈ B0 ∧ (∀ i : Fin m, marks i z ∈ C i) ∧
        ∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ A i} =
      {z : OmegaExt | pi z ∈ (B0 ∩ {omega | ∀ i : Fin k, X (t + times i) omega - X t omega ∈ A i}) ∧
        ∀ i : Fin m, marks i z ∈ C i} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hB, hM, hF⟩
      exact ⟨⟨hB, hF⟩, hM⟩
    · rintro ⟨⟨hB, hF⟩, hM⟩
      exact ⟨hB, hM, hF⟩
  rw [hset]
  have hBcap : MeasurableSet (B0 ∩ {omega : Omega | ∀ i : Fin k, X (t + times i) omega - X t omega ∈ A i}) :=
    hB0.inter hFut
  have e1 := hjoint m C B0 hC hB0
  have e2 := hjoint m C (B0 ∩ {omega : Omega | ∀ i : Fin k, X (t + times i) omega - X t omega ∈ A i}) hC hBcap
  have hP : P (B0 ∩ {omega : Omega | ∀ i : Fin k, X (t + times i) omega - X t omega ∈ A i}) =
      P B0 * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i} := by
    have heq : (B0 ∩ {omega : Omega | ∀ i : Fin k, X (t + times i) omega - X t omega ∈ A i}) =
        {omega | omega ∈ B0 ∧ ∀ i : Fin k, X (t + times i) omega - X t omega ∈ A i} := rfl
    rw [heq, hbase]
  rw [e2, hP, e1]
  ac_rfl
