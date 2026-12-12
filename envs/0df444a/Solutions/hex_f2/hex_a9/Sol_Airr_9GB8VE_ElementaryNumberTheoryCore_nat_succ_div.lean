-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.nat_succ_div
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:53:41.72972+00:00
-- url     : https://prove2.me/submissions/14f31bf7-1226-42ad-ae75-56b64754f629

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n p : Nat) (hp : 0 < p) :
    (n + 1) / p = n / p + if p ∣ (n + 1) then 1 else 0 := by
  exact Nat.succ_div
