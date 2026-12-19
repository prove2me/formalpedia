-- Prove2me | Theorems.hex_3b.hex_d4.Thm_Aird2026_relative_matrix_rank_eq
-- name    : Aird2026.relative_matrix_rank_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:33:38.962383+00:00
-- url     : https://prove2.me/theorems/3bd465c7-648a-5761-b46b-14f650235fc8
-- title:
--   Equation (12) ([HMSW, Section 5]): d(M_n(Z_m) : GL_n(Z_m)) = omega(m)
-- statement:
--   For n, m >= 2, the relative rank of M_n(Z_m) with respect to GL_n(Z_m) is omega(m).
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Equation (12), citing Hivert, Mitchell, Smith and Wilson, Section 5

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem relative_matrix_rank_eq (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    relRank (Mnm n m) (IsUnit.submonoid (Mnm n m)) = omega m := by
  sorry

end Aird2026
