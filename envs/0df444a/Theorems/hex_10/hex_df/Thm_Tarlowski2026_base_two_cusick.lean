-- Prove2me | Theorems.hex_10.hex_df.Thm_Tarlowski2026_base_two_cusick
-- name    : Tarlowski2026.base_two_cusick
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:18:23.686312+00:00
-- url     : https://prove2.me/theorems/10df300c-4c60-5f66-91b4-16eff5a7286b
-- title:
--   Base 2 (Cusick's conjecture, Cheng's theorem): c_t > 1/2 for every t >= 1 (open)
-- statement:
--   In base two every shift t >= 1 has mu_t(N) > 1/2, stated for the recursive family.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Equation (1.2)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem base_two_cusick (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 2 H) (t : ℕ) (ht : 1 ≤ t) :
    1 / 2 < H t 0 := by
  sorry

end Tarlowski2026
