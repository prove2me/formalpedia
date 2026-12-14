-- Prove2me | Theorems.hex_0e.hex_5e.Thm_Tarlowski2026_onedigit_tail
-- name    : Tarlowski2026.onedigit_tail
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:14:04.670186+00:00
-- url     : https://prove2.me/theorems/0e5e65ef-8328-5463-832e-bbacdebcff68
-- title:
--   Equation (2.5): H_m(x) = (b-m)/b 1_(x <= m) + m/b H_1(x+b-m) for m < b
-- statement:
--   For a one-digit shift m < b, H_m(x) = (b-m)/b times 1_(x <= m) plus m/b times H_1(x+b-m).
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Equation (2.5)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem onedigit_tail (b : ℕ) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) (m : ℕ)
    (hm : m < b) (x : ℤ) :
    H m x = ((b : ℝ) - m) / b * (if x ≤ m then 1 else 0) + (m : ℝ) / b * H 1 (x + b - m) := by
  sorry

end Tarlowski2026
