-- Prove2me | solution 1 for Aird2026.thm_rank_GL
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:25:28.445713+00:00
-- url     : https://prove2.me/submissions/b2e03925-c77f-4aee-8cb7-e73564bab8ec
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
import Theorems.hex_33.hex_b0.Thm_Aird2026_thm_rank_GL_lower_basic
import Theorems.hex_0b.hex_42.Thm_Aird2026_thm_rank_GL_lower_even
import Theorems.hex_6d.hex_e4.Thm_Aird2026_thm_rank_GL_upper
set_option autoImplicit false
open Matrix
open scoped MatrixGroups
open Aird2026

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    grank (GLnm n m) = max 2 (unitRank m + delta n m) := by
  apply le_antisymm (Aird2026.thm_rank_GL_upper n m hn hm)
  obtain ⟨h2, hu⟩ := Aird2026.thm_rank_GL_lower_basic n m hn hm
  refine max_le h2 ?_
  by_cases h : n = 2 ∧ 2 ∣ m
  · obtain ⟨rfl, he⟩ := h
    have := Aird2026.thm_rank_GL_lower_even m hm he
    simpa [delta, he] using this
  · simpa [delta, h] using hu
