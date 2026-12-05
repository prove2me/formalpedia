-- Prove2me | Theorems.hex_18.hex_a4.Thm_Kyprianou_Ch08_StageB_negativeTailContinuousIffAtomlessV1
-- name    : Kyprianou.Ch08.StageB.negativeTailContinuousIffAtomlessV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:45:47.630901+00:00
-- url     : https://prove2.me/theorems/18a4a26f-b676-5846-bc5f-882fb61934b2
-- title:
--   Continuity of the negative Lévy tail and absence of atoms
-- statement:
--   For a measure supported on negative values whose mass on each closed lower tail is finite, its strict descending tail is continuous at all positive heights if and only if the measure has no atoms at negative levels.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_bc.hex_af.Thm_AvramDividend_Classical_continuousOn_measureReal_Iic_negative_of_finite_noAtoms
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.negativeTailContinuousIffAtomlessV1 (ν : Measure ℝ) (hsupp : ν (Ici (0 : ℝ)) = 0)
    (hfin : ∀ a : ℝ, a < 0 → ν (Iic a) ≠ ⊤) :
    ContinuousOn (fun x : ℝ => (ν (Iio (-x))).toReal) (Ioi 0) ↔
      ∀ a : ℝ, a < 0 → ν {a} = 0 := by sorry
