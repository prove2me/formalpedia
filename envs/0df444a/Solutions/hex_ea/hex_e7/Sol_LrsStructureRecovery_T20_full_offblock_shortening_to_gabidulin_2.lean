-- Prove2me | solution 2 for LrsStructureRecovery.T20_full_offblock_shortening_to_gabidulin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:26:36.972046+00:00
-- url     : https://prove2.me/submissions/7ec4609e-4be0-4e5c-9be5-947ed4301b79

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (n n1 k : Nat)
    (hn1 : n1 ≤ n) (hk : n - n1 < k) (hkn : k ≤ n) :
    0 < k - (n - n1) ∧ k - (n - n1) ≤ n1 :=
  ⟨by omega, by omega⟩
