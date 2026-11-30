-- Prove2me | Theorems.hex_44.hex_74.Thm_Kyprianou_Ch06_survivingMarkedCountPrefixLaw
-- name    : Kyprianou.Ch06.survivingMarkedCountPrefixLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:11:58.569136+00:00
-- url     : https://prove2.me/theorems/4474ce2d-714d-4192-8bfe-3c325739d1d9
-- title:
--   Surviving marked count-prefix law
-- statement:
--   Equality of surviving count-prefix masses, common mark rectangles and count-clock-mark rectangle independence imply equality of all surviving marked observation cylinders.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Group.Arithmetic
import Theorems.hex_75.hex_0e.Thm_Kyprianou_Ch06_geometricCountTailRectangleFactorisation
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem survivingMarkedCountPrefixLaw {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (k : Nat) (t : Fin (k+1) → NNReal) (ht : Monotone t)
    (Ns Nf : NNReal → Omega → Nat) (Ys Yf : Nat → Omega → NNReal)
    (K : Omega → WithTop NNReal) (Z : Omega → WithTop Nat)
    (hK : Measurable K) (hZ : Measurable Z)
    (hNs : ∀ u, Measurable (Ns u)) (hNf : ∀ u, Measurable (Nf u))
    (hYs : ∀ n, Measurable (Ys n)) (hYf : ∀ n, Measurable (Yf n))
    (hmono : ∀ᵐ w ∂P, Monotone (fun u => Ns u w) ∧ Monotone (fun u => Nf u w))
    (hmass : ∀ a : Fin (k+1) → Nat,
      P {w | ∀ i, Ns (t i) w = a i} * P {w | (t (Fin.last k) : WithTop NNReal) < K w} =
      P {w | ∀ i, Nf (t i) w = a i} * P {w | (a (Fin.last k) : WithTop Nat) ≤ Z w})
    (hmarks : ∀ (n : Nat) (B : Fin n → Set NNReal), (∀ i, MeasurableSet (B i)) →
      P {w | ∀ i : Fin n, Ys i w ∈ B i} = P {w | ∀ i : Fin n, Yf i w ∈ B i})
    (hs : ∀ (a : Fin (k+1) → Nat) (n : Nat) (B : Fin n → Set NNReal),
      (∀ i, MeasurableSet (B i)) →
      P {w | (∀ j, Ns (t j) w = a j) ∧
        (t (Fin.last k) : WithTop NNReal) < K w ∧ (∀ i : Fin n, Ys i w ∈ B i)} =
      P {w | ∀ j, Ns (t j) w = a j} *
      P {w | (t (Fin.last k) : WithTop NNReal) < K w} *
      P {w | ∀ i : Fin n, Ys i w ∈ B i})
    (hf : ∀ (a : Fin (k+1) → Nat) (z : WithTop Nat) (n : Nat) (B : Fin n → Set NNReal),
      (∀ i, MeasurableSet (B i)) →
      P {w | (∀ j, Nf (t j) w = a j) ∧ Z w = z ∧ (∀ i : Fin n, Yf i w ∈ B i)} =
      P {w | ∀ j, Nf (t j) w = a j} *
      P {w | Z w = z} *
      P {w | ∀ i : Fin n, Yf i w ∈ B i})
    (m : Nat) (j : Fin m → Fin (k+1)) (B : Fin m → Set NNReal)
    (hB : ∀ i, MeasurableSet (B i)) :
    P {w | (t (Fin.last k) : WithTop NNReal) < K w ∧
      ∀ i : Fin m, (∑ l ∈ Finset.range (Ns (t (j i)) w), Ys l w) ∈ B i} =
    P {w | (Nf (t (Fin.last k)) w : WithTop Nat) ≤ Z w ∧
      ∀ i : Fin m, (∑ l ∈ Finset.range (Nf (t (j i)) w), Yf l w) ∈ B i} := by
  sorry
end Kyprianou.Ch06
