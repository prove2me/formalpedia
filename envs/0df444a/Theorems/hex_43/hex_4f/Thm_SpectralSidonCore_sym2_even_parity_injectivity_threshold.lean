-- Prove2me | Theorems.hex_43.hex_4f.Thm_SpectralSidonCore_sym2_even_parity_injectivity_threshold
-- name    : SpectralSidonCore.sym2_even_parity_injectivity_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:05:03.887743+00:00
-- url     : https://prove2.me/theorems/434ff78d-9f55-510e-ad8f-4d091a543326
-- title:
--   Sym2 even parity injectivity threshold: Theorem 5 (d=2 Symmetric Sharp Parity Injectivity Threshold at u <= sqrt(N)):
-- statement:
--   Theorem 5 (d=2 Symmetric Sharp Parity Injectivity Threshold at u <= sqrt(N)):
--       For genuine integer symmetric matrices with identical trace s1+s2 = s1'+s2' (forcing
--       s1-s2 === s1'-s2' mod 2), s1-s2 >= N, s1'-s2' >= N, and off-diagonal entries 0 <= u, u'
--       satisfying u^2 <= N and (u')^2 <= N (i.e., 2u <= 2*sqrt(N)), identical discriminants
--       uniquely determine (s1, s2, u).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.sym2_even_parity_injectivity_threshold` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L163-L214

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.sym2_even_parity_injectivity_threshold
    (N s1 s2 u s1' s2' u' : Int)
    (hX : N ≤ s1 - s2) (hX' : N ≤ s1' - s2')
    (hu0 : 0 ≤ u) (hu1 : u * u ≤ N)
    (hu0' : 0 ≤ u') (hu1' : u' * u' ≤ N)
    (htr : s1 + s2 = s1' + s2')
    (hdisc : (s1 - s2) * (s1 - s2) + (2 * u) * (2 * u) = (s1' - s2') * (s1' - s2') + (2 * u') * (2 * u')) :
    s1 = s1' ∧ s2 = s2' ∧ u = u' := by sorry
