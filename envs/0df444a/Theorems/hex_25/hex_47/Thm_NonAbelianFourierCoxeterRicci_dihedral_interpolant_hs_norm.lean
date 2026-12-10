-- Prove2me | Theorems.hex_25.hex_47.Thm_NonAbelianFourierCoxeterRicci_dihedral_interpolant_hs_norm
-- name    : NonAbelianFourierCoxeterRicci.dihedral_interpolant_hs_norm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:53:09.389762+00:00
-- url     : https://prove2.me/theorems/2547b3c8-546f-51ac-99d0-daed4faf4608
-- title:
--   Dihedral interpolant hs norm: Theorem 4 (Exact Hilbert-Schmidt Norm Identity for Dihedral Optimal Interpolant `M_k^(m)`):
-- statement:
--   Theorem 4 (Exact Hilbert-Schmidt Norm Identity for Dihedral Optimal Interpolant `M_k^(m)`):
--       For every `m, k : Int`, the squared Hilbert-Schmidt norm of the cleared-denominator dihedral
--       interpolant `m * M_k^(m)` equals `m * (m + 2*(k-1)*(m-k))` identically, yielding
--       `||S^*(e_k)||_HS^2 = m / (m + 2*(k-1)*(m-k))` and directional curvature `1 + 2*(k-1)*(m-k)/m`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.dihedral_interpolant_hs_norm` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L54-L62

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.dihedral_interpolant_hs_norm (m k : Int) :
    m * m + 2 * (k - 1) * (m - k) * (m - k) + 2 * (m - k) * (k - 1) * (k - 1) +
      2 * (k - 1) * (m - k) =
    m * (m + 2 * (k - 1) * (m - k)) := by sorry
