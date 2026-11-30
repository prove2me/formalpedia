-- Prove2me | Theorems.hex_3d.hex_21.Thm_Kyprianou_Ch06_geometricWalkMaximumSplitIndependence
-- name    : Kyprianou.Ch06.geometricWalkMaximumSplitIndependence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:21:35.623646+00:00
-- url     : https://prove2.me/theorems/3d210664-318d-5047-be25-897e04a44d8b
-- title:
--   Geometric walk maximum split independence, both tie conventions
-- statement:
--   At a geometric stopping time, a measurable selector characterised by strict comparisons before and weak comparisons after it, or the complementary convention, splits the stopped walk into independent time-position pairs.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii), solution p. 335

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem geometricWalkMaximumSplitIndependence {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma K : Omega → Nat) (strict : Bool)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hK : Measurable K) (hKle : ∀ w, K w ≤ Gamma w)
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (hcriterion : ∀ w k l, Gamma w = k+l → (K w = k ↔
      (∀ j : Nat, j < k → (if strict then S j w < S k w else S j w ≤ S k w)) ∧
      (∀ j : Nat, 0 < j → j ≤ l → (if !strict then S (k+j) w-S k w < 0 else
        S (k+j) w-S k w ≤ 0)))) :
    ∀ A B : Set (Nat × Real), MeasurableSet A → MeasurableSet B →
      P {w | (K w,S (K w) w) ∈ A ∧ (Gamma w-K w,S (Gamma w) w-S (K w) w) ∈ B} =
      P {w | (K w,S (K w) w) ∈ A} * P {w | (Gamma w-K w,S (Gamma w) w-S (K w) w) ∈ B} := by
  sorry
end Kyprianou.Ch06
