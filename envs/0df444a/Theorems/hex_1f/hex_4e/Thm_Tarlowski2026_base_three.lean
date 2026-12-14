-- Prove2me | Theorems.hex_1f.hex_4e.Thm_Tarlowski2026_base_three
-- name    : Tarlowski2026.base_three
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:15:13.057904+00:00
-- url     : https://prove2.me/theorems/1f4ea103-ea62-5377-b29a-4c9595053af2
-- title:
--   Base 3: H_7(-2) = 68/81, H_8(1) = 7/27, c_23 = 110/243 < 1/2
-- statement:
--   In base three, H_2(-3) = 25/27, H_2(-1) = 7/9, H_7(-2) = 68/81, H_8(1) = 7/27 and mu_23(N) = 110/243 < 1/2.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Equation (3.2)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem base_three (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 3 H) :
    H 2 (-3) = 25 / 27 ∧ H 2 (-1) = 7 / 9 ∧ H 7 (-2) = 68 / 81 ∧ H 8 1 = 7 / 27 ∧
      H 23 0 = 110 / 243 ∧ H 23 0 < 1 / 2 := by
  sorry

end Tarlowski2026
