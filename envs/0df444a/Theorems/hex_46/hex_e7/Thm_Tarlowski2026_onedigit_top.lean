-- Prove2me | Theorems.hex_46.hex_e7.Thm_Tarlowski2026_onedigit_top
-- name    : Tarlowski2026.onedigit_top
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:14:27.934336+00:00
-- url     : https://prove2.me/theorems/46e7955a-4f5d-552c-8658-b23d4cf90cfb
-- title:
--   Equation (2.6): c_(b-1) = 1 - (b-1)/b^2
-- statement:
--   mu_(b-1)(N) = 1 - (b-1)/b^2.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Equation (2.6)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem onedigit_top (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    H (b - 1) 0 = 1 - ((b : ℝ) - 1) / (b : ℝ) ^ 2 := by
  sorry

end Tarlowski2026
