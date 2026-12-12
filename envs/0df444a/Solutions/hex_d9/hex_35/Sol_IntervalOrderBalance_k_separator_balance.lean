-- Prove2me | solution 1 for IntervalOrderBalance.k_separator_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:25:13.297072+00:00
-- url     : https://prove2.me/submissions/80c9b246-c0ed-454b-9219-7c42266028c9

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (e0 e1 e2 k : Nat)
    (heq : e0 = e1) (hub : e2 ≤ k * e1) :
    e0 + e1 + e2 ≤ (k + 2) * e0 ∧ 2 * e0 ≤ e0 + e1 + e2 := by
  subst heq
  constructor
  · have hmul : (k + 2) * e0 = k * e0 + 2 * e0 := Nat.add_mul k 2 e0
    omega
  · omega
