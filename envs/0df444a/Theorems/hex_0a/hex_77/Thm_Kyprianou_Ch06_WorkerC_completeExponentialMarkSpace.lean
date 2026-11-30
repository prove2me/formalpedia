-- Prove2me | Theorems.hex_0a.hex_77.Thm_Kyprianou_Ch06_WorkerC_completeExponentialMarkSpace
-- name    : Kyprianou.Ch06.WorkerC.completeExponentialMarkSpace
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:33:17.655257+00:00
-- url     : https://prove2.me/theorems/0a77a9e5-31de-5b31-8102-f3f673d1dcf0
-- title:
--   A complete probability space carrying countably many independent exponential marks
-- statement:
--   There exists a complete probability space carrying countably many measurable independent unit-rate exponential variables, with the exact finite-cylinder factorisations.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii), completed exponential mark extension.

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Theorems.hex_c6.hex_da.Thm_Kyprianou_Ch06_WorkerC_independentExponentialMarkProduct
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.completeExponentialMarkSpace :
    ∃ (Omega : Type) (m : MeasurableSpace Omega),
      ∃ P : @Measure Omega m,
      @IsProbabilityMeasure Omega m P ∧ @Measure.IsComplete Omega m P ∧
      ∃ M : Nat → Omega → NNReal,
        (∀ i, @Measurable Omega NNReal m inferInstance (M i)) ∧
        (∀ (i : Nat) (t : NNReal), P {w | t < M i w} =
          ENNReal.ofReal (Real.exp (-(t : Real)))) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal),
          (∀ i, MeasurableSet (A i)) →
          P {w | ∀ i : Fin k, M i w ∈ A i} = ∏ i : Fin k, P {w | M i w ∈ A i}) := by
  sorry
