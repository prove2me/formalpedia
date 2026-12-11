-- Prove2me | Theorems.hex_25.hex_ed.Thm_LrsStructureRecovery_T15_lrs_c05_gf3_6_k3_exact
-- name    : LrsStructureRecovery.T15_lrs_c05_gf3_6_k3_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:12:05.243576+00:00
-- url     : https://prove2.me/theorems/25ed2ee0-9335-5591-a6b3-2bc8ee8dcae1
-- title:
--   T15 lrs c05 gf3 6 k3 exact: T15: Certified 2-Block LRS Benchmark C05 (GF(3^6), ell=2, n=12, k=3):
-- statement:
--   T15: Certified 2-Block LRS Benchmark C05 (GF(3^6), ell=2, n=12, k=3):
--       t=2 bound is 8 < 9 (defect 1) and t=3 bound is 10 < 12 (defect 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T15_lrs_c05_gf3_6_k3_exact` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L196-L201

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T15_lrs_c05_gf3_6_k3_exact :
    (2 * 3 + 2 * (2 - 2 + 1) = 8 ∧ 3 * 3 - 8 = 1) ∧
    (2 * 3 + 2 * (3 - 2 + 1) = 10 ∧ 4 * 3 - 10 = 2) := by sorry
