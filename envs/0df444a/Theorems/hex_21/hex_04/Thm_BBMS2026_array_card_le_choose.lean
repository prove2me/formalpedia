-- Prove2me | Theorems.hex_21.hex_04.Thm_BBMS2026_array_card_le_choose
-- name    : BBMS2026.array_card_le_choose
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:19:50.106046+00:00
-- url     : https://prove2.me/theorems/2104375b-d9d0-565f-883b-26a52ae4aef9
-- title:
--   Every Chebyshev array on 2d symbols with distance d has at most C(2d,d) rows
-- statement:
--   Any set of permutations of 2d symbols with pairwise Chebyshev distance at least d has at most C(2d,d) elements.
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Corollary 2 (label ub2), at the level of arrays

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem array_card_le_choose (d : ℕ) (A : Finset (Equiv.Perm (Fin (2 * d))))
    (hA : IsChebArray d A) : A.card ≤ (2 * d).choose d := by
  sorry

end BBMS2026
