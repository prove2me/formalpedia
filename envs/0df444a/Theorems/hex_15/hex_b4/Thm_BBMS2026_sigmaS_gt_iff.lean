-- Prove2me | Theorems.hex_15.hex_b4.Thm_BBMS2026_sigmaS_gt_iff
-- name    : BBMS2026.sigmaS_gt_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:22:00.677482+00:00
-- url     : https://prove2.me/theorems/15b46d9f-c48f-5c5e-8052-29c5899c83b1
-- title:
--   H(sigma_S) = S
-- statement:
--   For a d-subset S and a position x < 2d, sigma_S(x) > d iff x is in S.
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Proof of Theorem 5, Construction

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem sigmaS_gt_iff (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (2 * d))
    (hcard : S.card = d) (x : ℕ) (hx : x < 2 * d) :
    d < sigmaS d S x ↔ x ∈ S := by
  sorry

end BBMS2026
