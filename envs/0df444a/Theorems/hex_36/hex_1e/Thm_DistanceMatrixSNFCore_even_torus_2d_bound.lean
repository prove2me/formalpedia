-- Prove2me | Theorems.hex_36.hex_1e.Thm_DistanceMatrixSNFCore_even_torus_2d_bound
-- name    : DistanceMatrixSNFCore.even_torus_2d_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:44:31.912691+00:00
-- url     : https://prove2.me/theorems/361edb42-28fc-5cc2-8115-9879cd3b0b78
-- title:
--   Even torus 2d bound: 8. Two-dimensional even torus core order <= total vertex count: s1 + s2 + 1 <= (2*s1)*(2*s2)
-- statement:
--   8. Two-dimensional even torus core order <= total vertex count: s1 + s2 + 1 <= (2*s1)*(2*s2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.even_torus_2d_bound` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L67-L74

theorem DistanceMatrixSNFCore.even_torus_2d_bound (s1 s2 : Nat) (h1 : s1 ≥ 2) (h2 : s2 ≥ 2) :
    s1 + s2 + 1 ≤ (2 * s1) * (2 * s2) := by sorry
