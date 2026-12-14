-- Prove2me | Theorems.hex_04.hex_2e.Thm_Tarlowski2026_onedigit_small
-- name    : Tarlowski2026.onedigit_small
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:14:15.208288+00:00
-- url     : https://prove2.me/theorems/042e26f0-16a3-545f-ad48-18fdaeffad31
-- title:
--   Equation (2.6): c_m = (b-m)/b for 1 <= m <= b-2
-- statement:
--   For m + 2 <= b, mu_m(N) = (b-m)/b.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Equation (2.6)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem onedigit_small (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) (m : ℕ)
    (hm : m + 2 ≤ b) : H m 0 = ((b : ℝ) - m) / b := by
  sorry

end Tarlowski2026
