-- Prove2me | solution 1 for WeightedUnionClosed.choquet_step_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:39:17.902653+00:00
-- url     : https://prove2.me/submissions/70e3be45-b160-47d2-a3a3-6717d8815167

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (tprev t f M : Nat) (hM : t * f ≤ M) :
    t * ((t - tprev) * f) ≤ (t - tprev) * M := by
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hM
