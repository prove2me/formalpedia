-- Prove2me | Theorems.hex_26.hex_9f.Thm_Mata2024_Bridges_alternatingEpisodeCountDifference
-- name    : Mata2024.Bridges.alternatingEpisodeCountDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:33:57.96247+00:00
-- url     : https://prove2.me/theorems/269f8c78-8255-5178-8d22-a1decbb7a3e5
-- title:
--   alternatingEpisodeCountDifference
-- statement:
--   The difference of the finite upper and lower episode counts is precisely the indicator of an upper episode.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
open scoped Classical

theorem Mata2024.Bridges.alternatingEpisodeCountDifference (A B : ℕ → WithTop ℝ≥0)
    (hAB : ∀ n,A n ≤ B n ∧ B n ≤ A (n+1)) (t : ℝ≥0)
    (hF : ∃ N,∀ n ≥ N,(t:WithTop ℝ≥0)<A n ∧ (t:WithTop ℝ≥0)<B n) :
    (∑' n,if A n ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0).toReal -
      (∑' n,if B n ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0).toReal =
        if ∃ n, A n ≤ (t:WithTop ℝ≥0) ∧ (t:WithTop ℝ≥0)<B n then (1:ℝ) else 0 := by sorry
