-- Prove2me | Theorems.hex_10.hex_1c.Thm_BBMS2026_diagonal_upper_bound
-- name    : BBMS2026.diagonal_upper_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:20:12.574151+00:00
-- url     : https://prove2.me/theorems/101cca9d-93f0-5f2b-98b8-5a907468ddb7
-- title:
--   Corollary 2: P(2d,d) <= C(2d,d)
-- statement:
--   P(2d,d) <= C(2d,d) for every d.
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Corollary 2 (label ub2, cited from BHMS24)

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem diagonal_upper_bound (d : ℕ) : P (2 * d) d ≤ (2 * d).choose d := by
  sorry

end BBMS2026
