-- Prove2me | Theorems.hex_12.hex_be.Thm_KLP2012_Bridges_cadlagCompactUpperBound
-- name    : KLP2012.Bridges.cadlagCompactUpperBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:50:15.619046+00:00
-- url     : https://prove2.me/theorems/12bef356-b8f0-58c4-bba4-33c0b57bccc6
-- title:
--   A càdlàg path is bounded above on every compact time interval
-- statement:
--   The right-continuous and left-limit neighborhoods give local upper bounds, then use compactness.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open Set Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.cadlagCompactUpperBound (f : ℝ≥0 → ℝ)
    (hR : ∀ t,ContinuousWithinAt f (Ici t) t)
    (hL : ∀ t>0,∃ y,Tendsto f (𝓝[<] t) (𝓝 y))
    (T : ℝ≥0) : ∃ M : ℝ, ∀ t ≤ T,f t ≤ M  := by sorry
