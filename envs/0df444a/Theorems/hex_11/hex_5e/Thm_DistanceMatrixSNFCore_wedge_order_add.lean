-- Prove2me | Theorems.hex_11.hex_5e.Thm_DistanceMatrixSNFCore_wedge_order_add
-- name    : DistanceMatrixSNFCore.wedge_order_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:43:51.229168+00:00
-- url     : https://prove2.me/theorems/115e36c0-6653-5c36-ad36-36b619c503e8
-- title:
--   Wedge order add: 1. Wedge order identity for two pointed graphs on n1, n2 >= 1 vertices
-- statement:
--   1. Wedge order identity for two pointed graphs on n1, n2 >= 1 vertices.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.wedge_order_add` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L16-L19

theorem DistanceMatrixSNFCore.wedge_order_add (n1 n2 : Nat) (h1 : n1 ≥ 1) (h2 : n2 ≥ 1) :
    1 + (n1 - 1) + (n2 - 1) = n1 + n2 - 1 := by sorry
