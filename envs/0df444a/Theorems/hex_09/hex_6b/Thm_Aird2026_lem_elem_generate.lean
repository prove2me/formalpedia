-- Prove2me | Theorems.hex_09.hex_6b.Thm_Aird2026_lem_elem_generate
-- name    : Aird2026.lem_elem_generate
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:17:36.796487+00:00
-- url     : https://prove2.me/theorems/096b4e9a-37e6-5527-83c2-ddc37bee77dd
-- title:
--   Lemma 2.1: the elementary matrices E_ij generate SL_n(Z_m)
-- statement:
--   For n, m >= 2, the elements of SL_n(Z_m) of the form E_ij = I + e_ij with i != j generate SL_n(Z_m).
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Lemma 2.1

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem lem_elem_generate (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Subgroup.closure {A : SLnm n m | ∃ i j : Fin n, i ≠ j ∧ (A : Mnm n m) = elem n m i j 1} = ⊤ := by
  sorry

end Aird2026
