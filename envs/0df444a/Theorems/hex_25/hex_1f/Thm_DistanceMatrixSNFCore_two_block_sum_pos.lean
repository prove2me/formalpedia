-- Prove2me | Theorems.hex_25.hex_1f.Thm_DistanceMatrixSNFCore_two_block_sum_pos
-- name    : DistanceMatrixSNFCore.two_block_sum_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:45:19.626839+00:00
-- url     : https://prove2.me/theorems/251f7b89-0a71-5bb0-8115-aa660fef962d
-- title:
--   Two block sum pos: 18. Strict positivity of Graham-Hoffman-Hosoya two-block determinant sum
-- statement:
--   18. Strict positivity of Graham-Hoffman-Hosoya two-block determinant sum.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.two_block_sum_pos` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L175-L181

theorem DistanceMatrixSNFCore.two_block_sum_pos (a1 c1 a2 c2 : Nat)
    (ha1 : a1 ≥ 1) (hc1 : c1 ≥ 1) (ha2 : a2 ≥ 1) (hc2 : c2 ≥ 1) :
    a1 * c2 + a2 * c1 ≥ 2 := by sorry
