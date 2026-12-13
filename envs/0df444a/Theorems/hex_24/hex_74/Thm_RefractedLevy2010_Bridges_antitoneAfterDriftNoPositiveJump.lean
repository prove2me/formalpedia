-- Prove2me | Theorems.hex_24.hex_74.Thm_RefractedLevy2010_Bridges_antitoneAfterDriftNoPositiveJump
-- name    : RefractedLevy2010.Bridges.antitoneAfterDriftNoPositiveJump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:52.992133+00:00
-- url     : https://prove2.me/theorems/24746526-74bb-5aec-b305-50ff2c0ef741
-- title:
--   Subtracting a linear drift that makes a path antitone excludes positive jumps
-- statement:
--   Subtracting a linear drift that makes a path antitone excludes positive jumps.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter
open scoped NNReal Topology

theorem RefractedLevy2010.Bridges.antitoneAfterDriftNoPositiveJump (f : ℝ≥0 → ℝ) (d : ℝ)
    (h : Antitone (fun s => f s-d*(s:ℝ))) :
    ∀ t l,0<t → Tendsto f (𝓝[<] t) (𝓝 l) → f t ≤ l  := by sorry
