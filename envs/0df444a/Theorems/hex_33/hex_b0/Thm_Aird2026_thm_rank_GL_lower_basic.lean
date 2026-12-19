-- Prove2me | Theorems.hex_33.hex_b0.Thm_Aird2026_thm_rank_GL_lower_basic
-- name    : Aird2026.thm_rank_GL_lower_basic
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:20:26.209419+00:00
-- url     : https://prove2.me/theorems/33b0f2b4-9a14-5a05-b2e8-7ab6a2b9f1ce
-- title:
--   GL_n(Z_m) needs at least max(2, r(m)) generators
-- statement:
--   For n,m >= 2, d(GL_n(Z_m)) >= 2 and d(GL_n(Z_m)) >= d(Z_m^x) (the determinant is a surjection onto the unit group and GL_n(Z_m) is non-abelian).
-- source:
--   child lemma of Aird2026.thm_rank_GL

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem Aird2026.thm_rank_GL_lower_basic (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    2 ≤ Aird2026.grank (Aird2026.GLnm n m) ∧ Aird2026.unitRank m ≤ Aird2026.grank (Aird2026.GLnm n m) := by sorry
