-- Prove2me | Theorems.hex_43.hex_3f.Thm_Aird2026_ex_330
-- name    : Aird2026.ex_330
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:56:14.948089+00:00
-- url     : https://prove2.me/theorems/433f87e7-2c36-5ff5-b23f-f4f87be92995
-- title:
--   Example 5.3: the twelve ranks for m = 330 and n = 2, 3, 4
-- statement:
--   For m = 330: d(GL_n) = 4, 3, 3; d(PGL_n) = 4, 2, 3; d(M_n) = 8, 7, 7; d(PM_n) = 8, 6, 7 for n = 2, 3, 4.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Example 5.3

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem ex_330 :
    grank (GLnm 2 330) = 4 ∧ grank (GLnm 3 330) = 3 ∧ grank (GLnm 4 330) = 3 ∧
    grank (PGLnm 2 330) = 4 ∧ grank (PGLnm 3 330) = 2 ∧ grank (PGLnm 4 330) = 3 ∧
    mrank (Mnm 2 330) = 8 ∧ mrank (Mnm 3 330) = 7 ∧ mrank (Mnm 4 330) = 7 ∧
    mrank (PMnm 2 330) = 8 ∧ mrank (PMnm 3 330) = 6 ∧ mrank (PMnm 4 330) = 7 := by
  sorry

end Aird2026
