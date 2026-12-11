-- Prove2me | solution 1 for LrsStructureRecovery.T19_defect_strict_monotone_in_t
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:13:00.949609+00:00
-- url     : https://prove2.me/submissions/510d1ed9-d358-48b1-bae9-d193dbe9b68e

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (ell k t1 t2 : Nat)
    (ht1 : ell ≤ t1) (ht12 : t1 < t2) (hk : ell < k) :
    (t1 + 1 - ell) * (k - ell) < (t2 + 1 - ell) * (k - ell) := by
  apply Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
