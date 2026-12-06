-- Prove2me | Theorems.hex_0d.hex_57.Thm_PvsNP_subset_sum_counts_are_signed_tape_patch_coefficients
-- name    : PvsNP.subset_sum_counts_are_signed_tape_patch_coefficients
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:07:44.361903+00:00
-- url     : https://prove2.me/theorems/0d571879-fbaa-5215-898b-3a28d9e9036a
-- title:
--   A signed additive tape walk realizes subset-sum counts
-- statement:
--   Starting with a single addition at the origin, recursively form a walk by performing the previous walk at the origin and performing it again translated by the next weight, then returning to the origin. The net addition at an address is the number of indexed subsets of that sum, evaluated in the coefficient semiring.
-- source:
--   Subset-sum generating function implemented by repeated additive head walks.

import Mathlib

theorem PvsNP.subset_sum_counts_are_signed_tape_patch_coefficients {R : Type} [CommSemiring R] (weights : List ℤ) (address : ℤ) :
    let walk := weights.foldr (fun w (rest : List (ℤ × R)) =>
      rest ++ [(w, 0)] ++ rest ++ [(-w, 0)]) [(0, 1)]
    let sums := weights.foldr (fun w (rest : List ℤ) => rest ++ rest.map (fun z => w + z)) [0]
    let patch := walk.foldr (fun a p => LaurentPolynomial.C a.2 + LaurentPolynomial.T a.1 * p) 0
    patch.coeff address = (sums.count address : R) := by sorry
