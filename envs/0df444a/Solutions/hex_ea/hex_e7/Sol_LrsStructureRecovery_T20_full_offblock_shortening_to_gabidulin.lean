-- Prove2me | solution 1 for LrsStructureRecovery.T20_full_offblock_shortening_to_gabidulin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:24:35.060334+00:00
-- url     : https://prove2.me/submissions/5d039d21-3749-4d63-8e41-59a9b56a65ef

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
open LrsStructureRecovery
theorem solution (n n1 k : Nat) (hn1 : n1 ≤ n) (hk : n - n1 < k) (hkn : k ≤ n) :
    0 < k - (n - n1) ∧ k - (n - n1) ≤ n1 := by omega
