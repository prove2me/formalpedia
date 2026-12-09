-- Prove2me | solution 1 for DownwardClosedDelegationCore.binom_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:58:00.963648+00:00
-- url     : https://prove2.me/submissions/f3a212e8-4b43-45ae-9c1e-ff09bb1748a5

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
