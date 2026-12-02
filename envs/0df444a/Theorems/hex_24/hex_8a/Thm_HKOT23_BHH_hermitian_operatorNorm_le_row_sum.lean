-- Prove2me | Theorems.hex_24.hex_8a.Thm_HKOT23_BHH_hermitian_operatorNorm_le_row_sum
-- name    : HKOT23.BHH.hermitian_operatorNorm_le_row_sum
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:35.753173+00:00
-- url     : https://prove2.me/theorems/248a682b-c52f-58d3-a8d1-c9a87032e8fd
-- title:
--   Hermitian operator norm bound from absolute row sums
-- statement:
--   Let $I$ be a finite nonempty set and $A\in M_I(\mathbb C)$ a Hermitian matrix. If $\varepsilon\ge0$ and $\sum_{j\in I}|A_{ij}|\le\varepsilon$ for every row $i$, then the Euclidean operator norm satisfies
--   $$\|A\|_{\mathrm{op}}\le\varepsilon.$$
--
--   This turns entrywise Gram-matrix overlap estimates into the operator bounds used for permutation frames.
-- source:
--   Local proved source: [Solutions/HKOT23BHHHermitianRowBound.lean, lines 23–62](/home/krivi/internship/lean/Solutions/HKOT23BHHHermitianRowBound.lean:23) (source module Solutions.HKOT23BHHHermitianRowBound). Local Hermitian row-sum estimate used to implement the BHH16 permutation Gram bounds; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.hermitian_operatorNorm_le_row_sum {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (eps : ℝ) (heps : 0 ≤ eps)
    (hrow : ∀ i : I, (∑ j : I,‖A i j‖) ≤ eps) : ‖A‖ ≤ eps := by sorry
