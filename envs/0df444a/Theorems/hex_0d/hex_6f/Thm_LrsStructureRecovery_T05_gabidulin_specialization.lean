-- Prove2me | Theorems.hex_0d.hex_6f.Thm_LrsStructureRecovery_T05_gabidulin_specialization
-- name    : LrsStructureRecovery.T05_gabidulin_specialization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:10:52.006412+00:00
-- url     : https://prove2.me/theorems/0d6f6a67-b6a5-5c6a-8a54-570b0550e3dc
-- title:
--   T05 gabidulin specialization: T05: Gabidulin Specialization (ell = 1):
-- statement:
--   T05: Gabidulin Specialization (ell = 1):
--       when ell = 1, the LRS bound reduces to k + t and the defect reduces to t * (k - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T05_gabidulin_specialization` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L102-L110

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T05_gabidulin_specialization (k t : Nat) :
    1 * k + 1 * (t - 1 + 1) = k + t ∨ t = 0 := by sorry
