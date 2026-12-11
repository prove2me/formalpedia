-- Prove2me | solution 2 for WeightedUnionClosed.choquet_step_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:41:18.060834+00:00
-- url     : https://prove2.me/submissions/f449aa5c-fa30-4088-99a1-540c51d08783

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (tprev t f M : Nat) (hM : t * f ≤ M) :
    t * ((t - tprev) * f) ≤ (t - tprev) * M := by
  have heq : t * ((t - tprev) * f) = (t - tprev) * (t * f) := by
    rw [Nat.mul_left_comm]
  rw [heq]
  exact Nat.mul_le_mul_left (t - tprev) hM
