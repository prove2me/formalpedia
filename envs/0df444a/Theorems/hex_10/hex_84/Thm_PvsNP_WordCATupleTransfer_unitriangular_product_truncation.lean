-- Prove2me | Theorems.hex_10.hex_84.Thm_PvsNP_WordCATupleTransfer_unitriangular_product_truncation
-- name    : PvsNP.WordCATupleTransfer.unitriangular_product_truncation
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T09:41:48.218541+00:00
-- url     : https://prove2.me/theorems/1084885b-0398-5971-83c3-b4bd6268f9e0
-- title:
--   An ordered product of unitriangular matrices truncates to short ordered subsequences
-- statement:
--   For matrices of dimension $n$ over a semiring, let $N_1,\dots,N_s$ be strictly upper triangular. Expand the ordered product $(I+N_1)\cdots(I+N_s)$ by taking a subsequence of positions and multiplying its selected matrices in their original order. Terms with at least $n$ selected positions can all be deleted. The empty subsequence contributes the identity. Positions contribute with their multiplicity even when their matrices are equal.
-- source:
--   Ordered distributivity and the filtration by superdiagonals, used in binary-horizon word rules over fixed unitriangular groups.

import Mathlib

set_option autoImplicit false

theorem PvsNP.WordCATupleTransfer.unitriangular_product_truncation
    {n : ℕ} {R : Type} [Semiring R]
    (xs : List (Matrix (Fin n) (Fin n) R))
    (strict : ∀ M ∈ xs, ∀ (i j : Fin n), j.val ≤ i.val → M i j = 0) :
    (xs.map (1 + ·)).prod = ((xs.sublists'.filter fun ys => ys.length < n).map List.prod).sum := by sorry
