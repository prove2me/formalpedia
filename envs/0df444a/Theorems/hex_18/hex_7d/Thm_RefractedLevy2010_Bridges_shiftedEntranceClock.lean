-- Prove2me | Theorems.hex_18.hex_7d.Thm_RefractedLevy2010_Bridges_shiftedEntranceClock
-- name    : RefractedLevy2010.Bridges.shiftedEntranceClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:11.62048+00:00
-- url     : https://prove2.me/theorems/187d28f7-b1e8-542b-a005-1338561a7ef9
-- title:
--   Entrance clocks translate at a prior time
-- statement:
--   An open hit occurring no earlier than the restart time is a translated hit of the shifted path. Take infima in extended time.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open Set
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.shiftedEntranceClock (f : ℝ≥0 → ℝ) (A : Set ℝ) (τ : ℝ≥0)
    (hBefore : ∀ t < τ, f t ∉ A) :
    (⨅ t : ℝ≥0, ⨅ (_ : f t ∈ A), (t : ℝ≥0∞)) =
      (τ : ℝ≥0∞) + ⨅ s : ℝ≥0, ⨅ (_ : f (τ+s) ∈ A), (s : ℝ≥0∞)  := by sorry
