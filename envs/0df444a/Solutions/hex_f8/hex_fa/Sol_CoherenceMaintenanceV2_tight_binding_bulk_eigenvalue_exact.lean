-- Prove2me | solution 1 for CoherenceMaintenanceV2.tight_binding_bulk_eigenvalue_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:49:49.199344+00:00
-- url     : https://prove2.me/submissions/7bbd0ece-3e3e-4c5c-baf0-51b5aa7299cd

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution (K j : Nat) (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ K) :
    2 * (2 ^ (K - (j - 1)) + 2 ^ (K - (j + 1))) = 5 * 2 ^ (K - j) := by
  have h1 : K - (j - 1) = (K - j) + 1 := by omega
  have h2 : K - j = (K - (j + 1)) + 1 := by omega
  rw [h1, h2]
  simp only [Nat.pow_succ]
  omega
