-- Prove2me | Theorems.hex_36.hex_a8.Thm_Kyprianou_Ch06_Bridges_finiteMarkedEpochCountIncrements
-- name    : Kyprianou.Ch06.Bridges.finiteMarkedEpochCountIncrements
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:14:35.443712+00:00
-- url     : https://prove2.me/theorems/36a8ec3a-3610-4ccd-8720-805a00ff0019
-- title:
--   finiteMarkedEpochCountIncrements
-- statement:
--   On a finite marked epoch set, subtracting cumulative natural counts is exactly the count on the intervening half-open time rectangle.
-- source:
--   Kyprianou (2006), Theorem 6.15 and Lemma 6.18

import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Restrict
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.finiteMarkedEpochCountIncrements
    {E : Type} (z : NNReal → Option E) (A : Set E)
    (s t : NNReal) (hst : s ≤ t)
    (hfin : {u : NNReal | 0 < u ∧ u ≤ t ∧ ∃ e, z u = some e ∧ e ∈ A}.Finite) :
    ({u : NNReal | 0 < u ∧ u ≤ t ∧ ∃ e, z u = some e ∧ e ∈ A}).ncard -
    ({u : NNReal | 0 < u ∧ u ≤ s ∧ ∃ e, z u = some e ∧ e ∈ A}).ncard =
    ({u : NNReal | s < u ∧ u ≤ t ∧ ∃ e, z u = some e ∧ e ∈ A}).ncard := by
  sorry
