-- Prove2me | Theorems.hex_14.hex_8e.Thm_RefractedLevy2010_Bridges_cadlagCompactUpperBound
-- name    : RefractedLevy2010.Bridges.cadlagCompactUpperBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:15:10.834597+00:00
-- url     : https://prove2.me/theorems/148eb076-7e94-55f6-b755-92cd1f892641
-- title:
--   Càdlàg paths are bounded above on compact time intervals
-- statement:
--   Combine left and right local bounds and take a finite neighbourhood cover.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter
open scoped NNReal Topology

theorem RefractedLevy2010.Bridges.cadlagCompactUpperBound (f : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hL : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (T : ℝ≥0) :
    ∃ M : ℝ, ∀ s : ℝ≥0, s ≤ T → f s ≤ M  := by sorry
