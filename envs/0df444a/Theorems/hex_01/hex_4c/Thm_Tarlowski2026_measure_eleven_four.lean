-- Prove2me | Theorems.hex_01.hex_4c.Thm_Tarlowski2026_measure_eleven_four
-- name    : Tarlowski2026.measure_eleven_four
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:17:18.661034+00:00
-- url     : https://prove2.me/theorems/014c15ba-f270-5287-a070-8f85b2eda237
-- title:
--   mu_11 in base 4: 1/8 at 5, 9/32 at 2, 57/128 4^(-j) at -1-3j
-- statement:
--   In base four mu_11 puts mass 1/8 at 5, 9/32 at 2 and (57/128) 4^(-j) at -1-3j for every j >= 0.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Proof of Theorem 4.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem measure_eleven_four (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 4 H) :
    H 11 5 - H 11 6 = 1 / 8 ∧ H 11 2 - H 11 3 = 9 / 32 ∧
      ∀ j : ℕ, H 11 (-1 - 3 * j) - H 11 (-1 - 3 * j + 1) = 57 / 128 * (1 / 4) ^ j := by
  sorry

end Tarlowski2026
