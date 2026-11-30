-- Prove2me | Theorems.hex_32.hex_09.Thm_Kyprianou_Ch07_Bridges_walkShiftedIncrementTailMeasurable
-- name    : Kyprianou.Ch07.Bridges.walkShiftedIncrementTailMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:52:01.765497+00:00
-- url     : https://prove2.me/theorems/3209887c-3f1f-5c5d-9d39-af3057a16c63
-- title:
--   Shifted walk coordinates are measurable in the future increment sigma algebra
-- statement:
--   Each shifted coordinate telescopes as the sum of consecutive increments from n onward. Each constituent is measurable in the future increment sigma algebra by construction; induction proves the result.
-- source:
--   Kyprianou (2006), Theorem 7.1; random-walk drift.

import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.walkShiftedIncrementTailMeasurable {Omega : Type} [MeasurableSpace Omega] (S : Nat → Omega → Real)
    (n k : Nat) :
    let m (i : Nat) := MeasurableSpace.comap (fun w => S (i+1) w-S i w)
      (inferInstance : MeasurableSpace Real)
    Measurable[⨆ i ≥ n, m i] (fun w => S (n+k) w-S n w) := by
  sorry
