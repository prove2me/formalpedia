-- Prove2me | solution 2 for LrsStructureRecovery.T11_sum_rank_singleton_msrd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:24:47.444855+00:00
-- url     : https://prove2.me/submissions/d93c0d33-9a07-4921-b708-822502158ae2

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (n k : Nat) (hkn : k ≤ n) :
    n - k + 1 + k = n + 1 ∧ 1 ≤ n - k + 1 :=
  ⟨by omega, by omega⟩
