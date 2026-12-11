-- Prove2me | solution 2 for LrsStructureRecovery.T19_defect_strict_monotone_in_t
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:26:25.496093+00:00
-- url     : https://prove2.me/submissions/08b198cf-7c29-476f-8ce3-2768977595ae

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (ell k t1 t2 : Nat)
    (ht1 : ell ≤ t1) (ht12 : t1 < t2) (hk : ell < k) :
    (t1 + 1 - ell) * (k - ell) < (t2 + 1 - ell) * (k - ell) := by
  have hlt : t1 + 1 - ell < t2 + 1 - ell := by omega
  have hpos : 0 < k - ell := by omega
  exact Nat.mul_lt_mul_of_pos_right hlt hpos
