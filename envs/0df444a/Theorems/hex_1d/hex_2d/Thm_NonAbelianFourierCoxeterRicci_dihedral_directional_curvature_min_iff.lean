-- Prove2me | Theorems.hex_1d.hex_2d.Thm_NonAbelianFourierCoxeterRicci_dihedral_directional_curvature_min_iff
-- name    : NonAbelianFourierCoxeterRicci.dihedral_directional_curvature_min_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:54:00.149943+00:00
-- url     : https://prove2.me/theorems/1d2dde8a-26b7-51a7-bc01-850d5cec326d
-- title:
--   Dihedral directional curvature min iff: Theorem 9 (Exact Dihedral Directional Curvature Minimum `1` Attained Iff Simple Wall):
-- statement:
--   Theorem 9 (Exact Dihedral Directional Curvature Minimum `1` Attained Iff Simple Wall):
--       For all `m >= 2` and `1 <= k <= m`, `m + 2*(k-1)*(m-k) >= m`, with equality IF AND ONLY IF
--       `k = 1` or `k = m` (the two boundary simple walls of `I_2(m)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.dihedral_directional_curvature_min_iff` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L108-L125

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.dihedral_directional_curvature_min_iff (m k : Int) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    m ≤ m + 2 * (k - 1) * (m - k) ∧
    (m + 2 * (k - 1) * (m - k) = m ↔ k = 1 ∨ k = m) := by sorry
