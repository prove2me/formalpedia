-- Prove2me | solution 1 for LrsStructureRecovery.T11_sum_rank_singleton_msrd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:24:32.949679+00:00
-- url     : https://prove2.me/submissions/c8471d28-8aec-49c4-a62a-a8ae3c97027f

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
open LrsStructureRecovery
theorem solution (n k : Nat) (hkn : k ≤ n) : n - k + 1 + k = n + 1 ∧ 1 ≤ n - k + 1 := by omega
