-- Prove2me | Theorems.hex_2d.hex_91.Thm_DistanceMatrixSNFCore_arrowhead_factor_count
-- name    : DistanceMatrixSNFCore.arrowhead_factor_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:44:08.129546+00:00
-- url     : https://prove2.me/theorems/2d9165e6-a093-551f-a065-2e74a6dea7fe
-- title:
--   Arrowhead factor count: 4. Total invariant-factor count in Theorem 3.1 equals n_eff for b >= 2
-- statement:
--   4. Total invariant-factor count in Theorem 3.1 equals n_eff for b >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.arrowhead_factor_count` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L44-L47

theorem DistanceMatrixSNFCore.arrowhead_factor_count (n b : Nat) (hb : b ≥ 2) (hn : n ≥ b + 1) :
    (n - b + 1) + (b - 2) + 1 = n := by sorry
