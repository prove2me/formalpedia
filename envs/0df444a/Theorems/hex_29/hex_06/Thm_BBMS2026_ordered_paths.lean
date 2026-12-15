-- Prove2me | Theorems.hex_29.hex_06.Thm_BBMS2026_ordered_paths
-- name    : BBMS2026.ordered_paths
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:21:25.680144+00:00
-- url     : https://prove2.me/theorems/2906b44d-d777-50e1-8b22-e63930813cac
-- title:
--   Lemma 1: ordered unit-step paths, U <= D
-- statement:
--   If A and B are unit-step paths of length L with A <= B pointwise, A(L) = A(0) - 1 and B(L) = B(0) + 1, then for every integer h the number of up-steps of A at level >= h is at most the number of down-steps of B at level >= h + 1.
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Lemma 1

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem ordered_paths (A B : ℕ → ℤ) (L : ℕ) (h : ℤ)
    (hA : ∀ i < L, A (i + 1) = A i + 1 ∨ A (i + 1) = A i - 1)
    (hB : ∀ i < L, B (i + 1) = B i + 1 ∨ B (i + 1) = B i - 1)
    (hAB : ∀ i ≤ L, A i ≤ B i) (hAL : A L = A 0 - 1) (hBL : B L = B 0 + 1) :
    upCount A L h ≤ downCount B L h := by
  sorry

end BBMS2026
