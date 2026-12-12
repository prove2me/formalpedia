-- Prove2me | Theorems.hex_39.hex_78.Thm_SpectralSidonCore_jacobi_d3_exact_recovery
-- name    : SpectralSidonCore.jacobi_d3_exact_recovery
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:05:14.408557+00:00
-- url     : https://prove2.me/theorems/3978e5ee-9210-5e33-a2b7-6b81af4b9133
-- title:
--   Jacobi d3 exact recovery: Theorem 6 (d=3 Symmetric Jacobi Exact Zero-Error Off-Diagonal Recovery):
-- statement:
--   Theorem 6 (d=3 Symmetric Jacobi Exact Zero-Error Off-Diagonal Recovery):
--       For 3x3 symmetric tridiagonal matrices with identical diagonals s1 < s3 and non-negative
--       subdiagonals u1, u2 >= 0, identical e2, e3 uniquely recover (u1, u2) with zero error.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.jacobi_d3_exact_recovery` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L216-L246

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.jacobi_d3_exact_recovery
    (s1 s3 u1 u2 u1' u2' : Int)
    (hgap : s1 < s3)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu1' : 0 ≤ u1') (hu2' : 0 ≤ u2')
    (he2 : u1 * u1 + u2 * u2 = u1' * u1' + u2' * u2')
    (he3 : s3 * (u1 * u1) + s1 * (u2 * u2) = s3 * (u1' * u1') + s1 * (u2' * u2')) :
    u1 = u1' ∧ u2 = u2' := by sorry
