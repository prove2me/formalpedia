-- Prove2me | Theorems.hex_31.hex_55.Thm_DistanceMatrixSNFCore_tree_det_product
-- name    : DistanceMatrixSNFCore.tree_det_product
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:44:38.239477+00:00
-- url     : https://prove2.me/theorems/31551daf-248b-52e3-8a99-6201b49aa9f1
-- title:
--   Tree det product: 9. Tree / even-torus SNF product matches Graham-Pollak determinant: 2^(m-2) * (2*m) = m * 2^(m-1)
-- statement:
--   9. Tree / even-torus SNF product matches Graham-Pollak determinant: 2^(m-2) * (2*m) = m * 2^(m-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.tree_det_product` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L76-L85

theorem DistanceMatrixSNFCore.tree_det_product (m : Nat) (hm : m ≥ 2) :
    2 ^ (m - 2) * (2 * m) = m * 2 ^ (m - 1) := by sorry
