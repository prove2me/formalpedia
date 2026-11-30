-- Prove2me | Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
-- name    : Kyprianou.Ch06.weightedConsecutiveIncrementBlocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:37:26.414217+00:00
-- url     : https://prove2.me/theorems/1f690ebf-7008-5517-8ea1-3c263160982f
-- title:
--   Weighted consecutive increment block factorisation
-- statement:
--   A weighted increment rectangle law factors arbitrary measurable tests of two consecutive increment blocks, including empty blocks.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii), solutions p. 335

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Logic.Equiv.Fin.Basic
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem weightedConsecutiveIncrementBlocks {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (I : Nat → Omega → Real) (hI : ∀ i, Measurable (I i))
    (mu : Measure Real) [IsProbabilityMeasure mu]
    (A : Set Omega) (k l : Nat)
    (h : ∀ B : Fin (k+l) → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i : Fin (k+l), I i.val w ∈ B i}) =
        P A * ∏ i : Fin (k+l), mu (B i))
    (U : Set (Fin k → Real)) (V : Set (Fin l → Real))
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    P (A ∩ {w | (fun i : Fin k => I i.val w) ∈ U ∧
      (fun j : Fin l => I (k+j.val) w) ∈ V}) =
      P A * ((Measure.pi fun _ : Fin k => mu) U) *
        ((Measure.pi fun _ : Fin l => mu) V) := by
  sorry
end Kyprianou.Ch06
