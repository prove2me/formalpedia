-- Prove2me | Theorems.hex_0b.hex_42.Thm_Aird2026_thm_rank_GL_lower_even
-- name    : Aird2026.thm_rank_GL_lower_even
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:20:26.203638+00:00
-- url     : https://prove2.me/theorems/0b42bf7e-6540-542c-a79d-86649c2752cd
-- title:
--   GL_2(Z_m), m even, needs r(m)+1 generators
-- statement:
--   For m >= 2 even, d(GL_2(Z_m)) >= r(m)+1 where r(m)=d(Z_m^x). (For even m the 2-rank of Z_m^x is r(m); GL_2(Z_m) surjects onto Z_m^x x C_2 via (det, sign of the S_3 = GL_2(Z_2) quotient), whose rank is r(m)+1.)
-- source:
--   child lemma of Aird2026.thm_rank_GL

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem Aird2026.thm_rank_GL_lower_even (m : ℕ) (hm : 2 ≤ m) (he : 2 ∣ m) :
    Aird2026.unitRank m + 1 ≤ Aird2026.grank (Aird2026.GLnm 2 m) := by sorry
