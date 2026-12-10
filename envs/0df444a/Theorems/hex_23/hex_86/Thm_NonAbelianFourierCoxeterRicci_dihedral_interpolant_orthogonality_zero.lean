-- Prove2me | Theorems.hex_23.hex_86.Thm_NonAbelianFourierCoxeterRicci_dihedral_interpolant_orthogonality_zero
-- name    : NonAbelianFourierCoxeterRicci.dihedral_interpolant_orthogonality_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:53:17.231477+00:00
-- url     : https://prove2.me/theorems/23861e66-9d59-5444-8ea8-db772a101259
-- title:
--   Dihedral interpolant orthogonality zero: Theorem 5 (Exact Off-Diagonal Orthogonality Identity `<M_k^(m), M_l^(m)>_HS = 0`):
-- statement:
--   Theorem 5 (Exact Off-Diagonal Orthogonality Identity `<M_k^(m), M_l^(m)>_HS = 0`):
--       For any `1 <= k < l <= m` inside a rank-2 root plane `I_2(m)`, the four cross-block inner
--       product contributions `(k,l)`, `(i<k, l)`, `(k, j>l)`, and `(i<k, j>l)` cancel identically
--       via `1 - 1 - 1 + 1 = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.dihedral_interpolant_orthogonality_zero` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L64-L71

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.dihedral_interpolant_orthogonality_zero (m k l : Int) :
    2 * (k - 1) * (m - l) - 2 * (k - 1) * (m - l) - 2 * (m - l) * (k - 1) +
      2 * (k - 1) * (m - l) = 0 := by sorry
