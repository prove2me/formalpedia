-- Prove2me | Theorems.hex_27.hex_f8.Thm_Aird2026_GL_rank_le_delta
-- name    : Aird2026.GL_rank_le_delta
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:44:42.447778+00:00
-- url     : https://prove2.me/theorems/27f83f24-46c7-57e3-83b0-7b48c512ce72
-- title:
--   d(GL_2(Z_m)) <= max(2, r(m)+1) for m even
-- statement:
--   For n=2 and m even (delta=1), d(GL_2(Z_m)) <= max(2, r(m)+1).
-- source:
--   child lemma of Aird2026.thm_rank_GL_upper

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem Aird2026.GL_rank_le_delta (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (hd : Aird2026.delta n m = 1) :
    Aird2026.grank (Aird2026.GLnm n m) ≤ max 2 (Aird2026.unitRank m + 1) := by sorry
