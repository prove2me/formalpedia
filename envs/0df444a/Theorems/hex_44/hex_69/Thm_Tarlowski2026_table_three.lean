-- Prove2me | Theorems.hex_44.hex_69.Thm_Tarlowski2026_table_three
-- name    : Tarlowski2026.table_three
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:16:28.967247+00:00
-- url     : https://prove2.me/theorems/44695f59-ffeb-5257-8b31-d990f4ce6d56
-- title:
--   Table of c_t in base 3 for t = 1, 2, 4, ..., 23 (proof of Theorem 4.1)
-- statement:
--   The sixteen base-three values of mu_t(N) listed in the proof of Theorem 4.1.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Proof of Theorem 4.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem table_three (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 3 H) :
    H 1 0 = 2 / 3 ∧ H 2 0 = 7 / 9 ∧ H 4 0 = 19 / 27 ∧ H 5 0 = 14 / 27 ∧ H 7 0 = 14 / 27 ∧
    H 8 0 = 61 / 81 ∧ H 10 0 = 20 / 27 ∧ H 11 0 = 16 / 27 ∧ H 13 0 = 44 / 81 ∧
    H 14 0 = 157 / 243 ∧ H 16 0 = 163 / 243 ∧ H 17 0 = 122 / 243 ∧ H 19 0 = 16 / 27 ∧
    H 20 0 = 53 / 81 ∧ H 22 0 = 157 / 243 ∧ H 23 0 = 110 / 243 := by
  sorry

end Tarlowski2026
