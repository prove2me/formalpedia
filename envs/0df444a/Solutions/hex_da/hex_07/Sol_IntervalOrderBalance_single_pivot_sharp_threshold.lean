-- Prove2me | solution 1 for IntervalOrderBalance.single_pivot_sharp_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:26:14.936668+00:00
-- url     : https://prove2.me/submissions/9f7e7b3b-338e-4a3e-af55-be0e9f87ed0c

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (m lb rb : Nat)
    (hlb : 2 ≤ lb) (hlr : lb ≤ rb) (_hrb : rb ≤ m - 1) (hm : 8 ≤ m) :
    4 ≤ m - lb ∨ 4 ≤ rb - 1 := by
  omega
