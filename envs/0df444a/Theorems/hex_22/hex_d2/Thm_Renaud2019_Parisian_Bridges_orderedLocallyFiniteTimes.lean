-- Prove2me | Theorems.hex_22.hex_d2.Thm_Renaud2019_Parisian_Bridges_orderedLocallyFiniteTimes
-- name    : Renaud2019.Parisian.Bridges.orderedLocallyFiniteTimes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:15:18.865232+00:00
-- url     : https://prove2.me/theorems/22d222c0-ae43-5eac-aac8-a382d0088435
-- title:
--   Increasing enumeration of locally finite times
-- statement:
--   Choose the first time and successive minima, then use finiteness of bounded prefixes to show that the enumeration is exhaustive and diverges.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Order.MonotoneConvergence

open Set Filter
open scoped NNReal Topology

theorem Renaud2019.Parisian.Bridges.orderedLocallyFiniteTimes (S : Set ℝ≥0)
    (hpos : S ⊆ Ioi 0)
    (hfin : ∀ a : ℝ≥0, (S ∩ Iic a).Finite)
    (hunb : ∀ a : ℝ≥0, ∃ s ∈ S, a < s) :
    ∃ T : ℕ → ℝ≥0, 0 < T 0 ∧ StrictMono T ∧ Tendsto T atTop atTop ∧ range T = S := by sorry
