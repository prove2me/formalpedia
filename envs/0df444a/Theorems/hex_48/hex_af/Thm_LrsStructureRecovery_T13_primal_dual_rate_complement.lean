-- Prove2me | Theorems.hex_48.hex_af.Thm_LrsStructureRecovery_T13_primal_dual_rate_complement
-- name    : LrsStructureRecovery.T13_primal_dual_rate_complement
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:11:53.749768+00:00
-- url     : https://prove2.me/theorems/48af6e90-6c84-5d62-88b9-ffb4b378c772
-- title:
--   T13 primal dual rate complement: T13: Primal-vs-Dual Rate Coverage Complementarity:
-- statement:
--   T13: Primal-vs-Dual Rate Coverage Complementarity:
--       if a code has rate > 1/2 (k > n - k), its dual has strictly smaller dimension n - k < k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T13_primal_dual_rate_complement` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L183-L187

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T13_primal_dual_rate_complement (n k : Nat) (hhigh : n < 2 * k) (hkn : k ≤ n) :
    n - k < k ∧ (n - k) + k = n := by sorry
