-- Prove2me | Theorems.hex_27.hex_75.Thm_Kyprianou_Ch06_WorkerC_markedClockFullPathIndependence
-- name    : Kyprianou.Ch06.WorkerC.markedClockFullPathIndependence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:54:51.81385+00:00
-- url     : https://prove2.me/theorems/27755cee-32cb-518c-8c06-2f60559de514
-- title:
--   Marked-clock finite prefix hypotheses imply independent mark sequence and whole path independence
-- statement:
--   The finite-prefix mark product law and finite-prefix cross-cylinder factorisation in the marked-clock definition imply mutual independence of all marks and independence of the entire mark sequence from the entire process path.
-- source:
--   Kyprianou (2006), Definition 6.1; marked-clock renewal argument.

import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.BigOperators.Fin
open MeasureTheory ProbabilityTheory MeasurableSpace Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.markedClockFullPathIndependence {Omega I E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → NNReal) (X : I → Omega → E)
    (hM : ∀ i, Measurable (M i)) (hX : ∀ t, Measurable (X t))
    (hPrefix : ∀ (k : Nat) (A : Fin k → Set NNReal),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, M i w ∈ A i} =
        ∏ i : Fin k, P {w | M i w ∈ A i})
    (hRect : ∀ (k m : Nat) (A : Fin k → Set NNReal)
      (B : Fin m → Set E) (times : Fin m → I),
      (∀ i, MeasurableSet (A i)) → (∀ j, MeasurableSet (B j)) →
      P {w | (∀ i : Fin k, M i w ∈ A i) ∧ (∀ j : Fin m, X (times j) w ∈ B j)} =
        P {w | ∀ i : Fin k, M i w ∈ A i} * P {w | ∀ j : Fin m, X (times j) w ∈ B j}) :
    iIndepFun M P ∧ IndepFun (fun w i => M i w) (fun w t => X t w) P := by
  sorry
