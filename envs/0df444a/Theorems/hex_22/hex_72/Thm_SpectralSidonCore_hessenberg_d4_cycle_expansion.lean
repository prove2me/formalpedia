-- Prove2me | Theorems.hex_22.hex_72.Thm_SpectralSidonCore_hessenberg_d4_cycle_expansion
-- name    : SpectralSidonCore.hessenberg_d4_cycle_expansion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:04:55.220504+00:00
-- url     : https://prove2.me/theorems/2272d4e3-2e8b-5cd6-806e-4752d583e9d2
-- title:
--   Hessenberg d4 cycle expansion: Theorem 4 (d=4 Hessenberg Exact Cycle-Expansion Identity):
-- statement:
--   Theorem 4 (d=4 Hessenberg Exact Cycle-Expansion Identity):
--       Certifies the exact 4x4 recursive Hessenberg polynomial p4(t) showing all 6 upper-triangular
--       linear terms across levels l=1,2,3 plus the unique disjoint 2-cycle product +4*u12*u34.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.hessenberg_d4_cycle_expansion` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L118-L161

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.hessenberg_d4_cycle_expansion
    (t s1 s2 s3 s4 u12 u23 u34 u13 u24 u14 : Int) :
    let d1 : Int := t - s1
    let d2 : Int := t - s2
    let d3 : Int := t - s3
    let d4 : Int := t - s4
    let p2 : Int := d2 * d1 - 2 * u12
    let p3 : Int := d3 * p2 - 2 * u23 * d1 - 4 * u13
    let p4 : Int := d4 * p3 - 2 * u34 * p2 - 4 * u24 * d1 - 8 * u14
    p4 = d1 * d2 * d3 * d4
       - 2 * u12 * d3 * d4
       - 2 * u23 * d1 * d4
       - 2 * u34 * d1 * d2
       - 4 * u13 * d4
       - 4 * u24 * d1
       - 8 * u14
       + 4 * u12 * u34 := by sorry
