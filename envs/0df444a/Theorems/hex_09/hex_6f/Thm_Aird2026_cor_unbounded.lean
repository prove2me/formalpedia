-- Prove2me | Theorems.hex_09.hex_6f.Thm_Aird2026_cor_unbounded
-- name    : Aird2026.cor_unbounded
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:58:10.271614+00:00
-- url     : https://prove2.me/theorems/096f9606-077c-5456-a9a7-603e7a6b6df2
-- title:
--   Corollary 5.4: projectivisation lowers the rank by an unbounded amount
-- statement:
--   For odd n >= 3 and k >= 2 there are infinitely many odd squarefree m with exactly k prime divisors such that SL_n(Z_m) -> PGL_n(Z_m) is bijective, d(GL_n(Z_m)) = k, d(PGL_n(Z_m)) = 2, d(M_n(Z_m)) = 2k and d(PM_n(Z_m)) = k + 2.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Corollary 5.4

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem cor_unbounded (n k : ℕ) (hn : 3 ≤ n) (hodd : Odd n) (hk : 2 ≤ k) :
    Set.Infinite {m : ℕ | Odd m ∧ Squarefree m ∧ omega m = k ∧
      Function.Bijective (SpecialLinearGroup.toPGL : SLnm n m →* PGLnm n m) ∧
      grank (GLnm n m) = k ∧ grank (PGLnm n m) = 2 ∧
      mrank (Mnm n m) = 2 * k ∧ mrank (PMnm n m) = k + 2} := by
  sorry

end Aird2026
