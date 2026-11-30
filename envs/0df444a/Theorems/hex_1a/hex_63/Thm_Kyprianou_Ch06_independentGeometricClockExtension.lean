-- Prove2me | Theorems.hex_1a.hex_63.Thm_Kyprianou_Ch06_independentGeometricClockExtension
-- name    : Kyprianou.Ch06.independentGeometricClockExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:35:03.430817+00:00
-- url     : https://prove2.me/theorems/1a63c916-e14b-5458-a305-f4a8728aa6a2
-- title:
--   Independent geometric clock extension of a random walk
-- statement:
--   Adjoin an independent geometric clock using the product probability measure; preserve the original walk law, iid increment rectangles, and zero initial state.
-- source:
--   Kyprianou (2006), Exercise 6.9, pp. 334–336

import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem independentGeometricClockExtension {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (p : Real) (hp : 0<p ∧ p<1) :
    ∃ Q : Measure (Omega × Nat), IsProbabilityMeasure Q ∧
      Q.map Prod.fst=P ∧
      (∀ n : Nat, Measurable (fun z : Omega × Nat => S n z.1)) ∧
      (∀ᵐ z ∂Q, S 0 z.1=0) ∧
      (∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        Q {z | ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1 ∈ A i} =
          ∏ i : Fin k, Q {z | S 1 z.1 ∈ A i}) ∧
      (∀ n : Nat, Q {z | z.2=n}=ENNReal.ofReal (p*(1-p)^n)) ∧
      (∀ (n k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        Q {z | z.2=n ∧ ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i} =
          Q {z | z.2=n} * Q {z | ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i}) := by
  sorry
end Kyprianou.Ch06
