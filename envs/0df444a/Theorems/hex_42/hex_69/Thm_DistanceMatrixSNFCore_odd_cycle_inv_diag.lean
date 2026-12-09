-- Prove2me | Theorems.hex_42.hex_69.Thm_DistanceMatrixSNFCore_odd_cycle_inv_diag
-- name    : DistanceMatrixSNFCore.odd_cycle_inv_diag
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:44:49.487567+00:00
-- url     : https://prove2.me/theorems/42693b82-97b9-52a3-b11f-4810f96c829a
-- title:
--   Odd cycle inv diag: 13. Odd-cycle Gromov inverse diagonal entry congruence: (4*r - 2) + 4 = 2*(2*r + 1)
-- statement:
--   13. Odd-cycle Gromov inverse diagonal entry congruence: (4*r - 2) + 4 = 2*(2*r + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.odd_cycle_inv_diag` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L123-L126

theorem DistanceMatrixSNFCore.odd_cycle_inv_diag (r : Nat) (hr : r ≥ 1) :
    (4 * r - 2) + 4 = 2 * (2 * r + 1) := by sorry
