-- Prove2me | Theorems.hex_45.hex_f5.Thm_LrsStructureRecovery_T03_overbeck_lrs_defect_factorization
-- name    : LrsStructureRecovery.T03_overbeck_lrs_defect_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:10:37.646934+00:00
-- url     : https://prove2.me/theorems/45f5a0e1-59ae-57e4-8016-b18d73019231
-- title:
--   T03 overbeck lrs defect factorization: T03: Exact Overbeck-LRS Dimension Defect Factorization:
-- statement:
--   T03: Exact Overbeck-LRS Dimension Defect Factorization:
--       for t >= ell and k >= ell, the random dimension (t+1)*k minus the ell-block LRS
--       upper bound ell*k + ell*(t - ell + 1) equals (t + 1 - ell) * (k - ell) identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T03_overbeck_lrs_defect_factorization` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L74-L92

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T03_overbeck_lrs_defect_factorization (ell k t : Nat) (ht : ell ≤ t) (hk : ell ≤ k) :
    (t + 1) * k - (ell * k + ell * (t - ell + 1)) = (t + 1 - ell) * (k - ell) := by sorry
