-- Prove2me | Theorems.hex_1a.hex_1d.Thm_Tarlowski2026_family_unique
-- name    : Tarlowski2026.family_unique
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:13:42.07587+00:00
-- url     : https://prove2.me/theorems/1a1dc963-e42f-563f-8de8-7822bac8d730
-- title:
--   mu_0 and mu_1 determine all further measures: the recursion has at most one solution
-- statement:
--   Any two families satisfying the recursion with the same H_0 and H_1 are equal.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Section 2

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem family_unique (b : ℕ) (hb : 2 ≤ b) (H H' : ℕ → ℤ → ℝ)
    (hH : IsTailFamily b H) (hH' : IsTailFamily b H') : H = H' := by
  sorry

end Tarlowski2026
