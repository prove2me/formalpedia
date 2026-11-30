-- Prove2me | Theorems.hex_19.hex_87.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlockMap
-- name    : Kyprianou.Ch06.weightedConsecutiveIncrementBlockMap
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:18:33.891365+00:00
-- url     : https://prove2.me/theorems/19871899-22f7-5754-a3e7-2c82de8677d3
-- title:
--   Weighted consecutive increment block law
-- statement:
--   Extend the finite rectangle identity to the product law of consecutive increment vectors, by uniqueness on a generating pi-system and reindexing finite products.
-- source:
--   Kyprianou (2006), Exercise 6.9, pp. 334–336

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Logic.Equiv.Fin.Basic
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem weightedConsecutiveIncrementBlockMap {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (I : Nat → Omega → Real) (hI : ∀ i, Measurable (I i))
    (mu : Measure Real) [IsProbabilityMeasure mu]
    (A : Set Omega) (k l : Nat)
    (h : ∀ B : Fin (k+l) → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i : Fin (k+l), I i.val w ∈ B i}) =
        P A * ∏ i : Fin (k+l), mu (B i))
    :
    (P.restrict A).map (fun w => ((fun i : Fin k => I i.val w),
      (fun j : Fin l => I (k+j.val) w))) =
      P A • ((Measure.pi fun _ : Fin k => mu).prod (Measure.pi fun _ : Fin l => mu)) := by
  sorry
end Kyprianou.Ch06
