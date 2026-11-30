-- Prove2me | Theorems.hex_18.hex_9b.Thm_Kyprianou_Ch06_geometricIIDMarkProduct
-- name    : Kyprianou.Ch06.geometricIIDMarkProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:09:05.140218+00:00
-- url     : https://prove2.me/theorems/189bef5f-4c3c-55bf-a40c-ac07b4c75e9b
-- title:
--   Independent geometric count and iid mark product
-- statement:
--   Construct a geometric count independent of an infinite iid mark sequence on a product space, with the exact finite rectangle laws.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii)

import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Fin
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem geometricIIDMarkProduct {E : Type} [MeasurableSpace E]
    (mu : Measure E) [IsProbabilityMeasure mu] (r : ENNReal)
    (hr : 0 < r) (hr1 : r < 1) :
    ∃ Q : Measure (Nat × (Nat → E)), IsProbabilityMeasure Q ∧
      (∀ k : Nat, Q {z | z.1 = k} = r * (1-r)^k) ∧
      (∀ (i : Nat) (A : Set E), MeasurableSet A →
        Q {z | z.2 i ∈ A} = mu A) ∧
      (∀ (k : Nat) (A : Fin k → Set E), (∀ i, MeasurableSet (A i)) →
        Q {z | ∀ i : Fin k, z.2 i ∈ A i} =
          ∏ i : Fin k, Q {z | z.2 i ∈ A i}) ∧
      (∀ (k m : Nat) (A : Fin m → Set E), (∀ i, MeasurableSet (A i)) →
        Q {z | z.1 = k ∧ (∀ i : Fin m, z.2 i ∈ A i)} =
          Q {z | z.1 = k} * Q {z | ∀ i : Fin m, z.2 i ∈ A i}) := by
  sorry
end Kyprianou.Ch06
