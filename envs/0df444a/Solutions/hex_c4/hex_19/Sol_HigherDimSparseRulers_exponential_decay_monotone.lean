-- Prove2me | solution 1 for HigherDimSparseRulers.exponential_decay_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:40:32.347505+00:00
-- url     : https://prove2.me/submissions/8dbde73f-b5bf-4ff2-8031-795e37a67355

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9
import Theorems.hex_b0.hex_bf.Thm_HigherDimSparseRulers_exponential_nontensorizability_threshold

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (m : Nat) (hm : 4 ≤ m) :
    2 * (1000 : Nat) ^ m < (1217 : Nat) ^ m := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases h4 : n < 4
    · have hn : n = 3 := by omega
      subst hn
      exact exponential_nontensorizability_threshold
    · have hge : 4 ≤ n := by omega
      have hprev := ih hge
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : 2 * (1000 ^ n * 1000) = (2 * 1000 ^ n) * 1000 := by
        rw [Nat.mul_assoc]
      rw [h1]
      have h2 : (2 * 1000 ^ n) * 1000 < 1217 ^ n * 1000 :=
        Nat.mul_lt_mul_of_pos_right hprev (by decide)
      have h3 : 1217 ^ n * 1000 ≤ 1217 ^ n * 1217 :=
        Nat.mul_le_mul_left _ (by decide)
      exact Nat.lt_of_lt_of_le h2 h3
