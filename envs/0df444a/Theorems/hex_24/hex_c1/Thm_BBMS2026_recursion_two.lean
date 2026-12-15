-- Prove2me | Theorems.hex_24.hex_c1.Thm_BBMS2026_recursion_two
-- name    : BBMS2026.recursion_two
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:20:51.106857+00:00
-- url     : https://prove2.me/theorems/24c1975c-db5b-52ca-962e-7f3b21a5ec8a
-- title:
--   Theorem 3 (BHMS24): P(n,2) >= P(n-2,2) C(n,2) for n >= 4
-- statement:
--   For n >= 4, P(n-2,2) C(n,2) <= P(n,2).
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Theorem 3 (label recursion_2, cited from BHMS24)

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem recursion_two (n : ℕ) (hn : 4 ≤ n) :
    P (n - 2) 2 * n.choose 2 ≤ P n 2 := by
  sorry

end BBMS2026
