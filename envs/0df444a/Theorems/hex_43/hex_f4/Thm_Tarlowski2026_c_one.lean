-- Prove2me | Theorems.hex_43.hex_f4.Thm_Tarlowski2026_c_one
-- name    : Tarlowski2026.c_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:14:40.418949+00:00
-- url     : https://prove2.me/theorems/43f4a075-7c49-570d-81c4-bbd09d0f51a9
-- title:
--   c_1 = (b-1)/b > 1/2 for b >= 3
-- statement:
--   For b >= 3, mu_1(N) = (b-1)/b, which exceeds 1/2.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Proof of Theorem 1.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem c_one (b : ℕ) (hb : 3 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    H 1 0 = ((b : ℝ) - 1) / b ∧ (1 : ℝ) / 2 < H 1 0 := by
  sorry

end Tarlowski2026
