-- Prove2me | Theorems.hex_28.hex_c2.Thm_Kyprianou_Ch06_WorkerC_negativeDriftMarkedClockWitness
-- name    : Kyprianou.Ch06.WorkerC.negativeDriftMarkedClockWitness
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:31:51.692367+00:00
-- url     : https://prove2.me/theorems/28c2b9c7-d548-59f2-9e2e-23045f72eae2
-- title:
--   Deterministic negative unit drift with exponential initial mark is an admissible maximum-clock witness
-- statement:
--   On a complete probability space with iid unit-rate exponential marks, the deterministic process X(t)=-t and constant clock L(t)=M(0) satisfy the full Levy, admissible local-time, complete filtration, adaptedness and independent-of-past premises. Its running supremum is bounded almost surely, while the process is not the zero process.
-- source:
--   Countermodel audit of the raw path-product formalisation of Kyprianou (2006), Theorem 6.10.

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_dc.hex_c5.Thm_Kyprianou_Ch06_WorkerC_markedClockStieltjesSupport
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.negativeDriftMarkedClockWitness {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (M : Nat → Omega → NNReal)
    (hm : ∀ i, Measurable (M i))
    (htail : ∀ (i : Nat) (t : NNReal), P {w | t < M i w} =
      ENNReal.ofReal (Real.exp (-(t : Real))))
    (hi : ∀ (k : Nat) (A : Fin k → Set NNReal),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, M i w ∈ A i} = ∏ i : Fin k, P {w | M i w ∈ A i}) :
    let X : NNReal → Omega → Real := fun t _ => -(t : Real)
    let L : NNReal → Omega → NNReal := fun _ w => M 0 w
    let F : NNReal → MeasurableSpace Omega := fun _ => inferInstance
    IsRealLevyProcess P X ∧ IsAdmissibleLocalTimeAtMaximum P F X L ∧
    (∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A) ∧
    (∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t)) ∧
    (∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ (∀ i : Fin k, X (s + times i) w - X s w ∈ A i)} =
      P B * P {w | ∀ i : Fin k, X (times i) w ∈ A i}) ∧
    P {w | BddAbove (range (fun t : NNReal => X t w))} = 1 ∧
    P {w | ∀ t : NNReal, X t w = 0} = 0 := by
  sorry
