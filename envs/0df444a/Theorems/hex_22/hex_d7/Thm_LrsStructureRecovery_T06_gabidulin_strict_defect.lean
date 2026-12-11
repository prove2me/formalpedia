-- Prove2me | Theorems.hex_22.hex_d7.Thm_LrsStructureRecovery_T06_gabidulin_strict_defect
-- name    : LrsStructureRecovery.T06_gabidulin_strict_defect
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:11:01.17383+00:00
-- url     : https://prove2.me/theorems/22d726ec-444e-5085-bab3-0e9d6ec0760f
-- title:
--   T06 gabidulin strict defect: T06: Gabidulin Strict Defect for k >= 2 and t >= 1:
-- statement:
--   T06: Gabidulin Strict Defect for k >= 2 and t >= 1:
--       (t + 1) * k - (k + t) = t * (k - 1) > 0 (certificates C01, C02, C03).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T06_gabidulin_strict_defect` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L112-L125

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T06_gabidulin_strict_defect (k t : Nat) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    (t + 1) * k - (k + t) = t * (k - 1) ∧ 0 < t * (k - 1) := by sorry
