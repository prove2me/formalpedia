-- Prove2me | Theorems.hex_2e.hex_89.Thm_Aird2026_thm_rank_PGL
-- name    : Aird2026.thm_rank_PGL
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:43:29.034816+00:00
-- url     : https://prove2.me/theorems/2e89de74-5a95-5ec8-91ca-998e7721a70f
-- title:
--   Theorem 1.1: d(PGL_n(Z_m)) = max{2, r_n(m) + delta_{n,m}}
-- statement:
--   For n, m >= 2, the rank of PGL_n(Z_m) equals max{2, r_n(m) + delta_{n,m}}, where r_n(m) is the rank of U/U^n.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Theorem 1.1

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem thm_rank_PGL (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    grank (PGLnm n m) = max 2 (projUnitRank n m + delta n m) := by
  sorry

end Aird2026
