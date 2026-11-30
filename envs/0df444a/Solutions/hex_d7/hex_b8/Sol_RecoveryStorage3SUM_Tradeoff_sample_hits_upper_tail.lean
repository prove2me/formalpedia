-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_hits_upper_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:18:10.561637+00:00
-- url     : https://prove2.me/submissions/056c1075-501b-4677-946b-20fe68a695c0

import Theorems.hex_f6.hex_7d.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_factorial_moment

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m k : ℕ) :
    ((U.powersetCard m).filter (fun R => k ≤ (R ∩ W).card)).card * U.card.choose k ≤
      m.choose k * W.card.choose k * U.card.choose m := by
  have hmom := sample_hits_factorial_moment U W hW m k
  rw [← hmom]
  apply Nat.mul_le_mul_right
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_le_sum (fun R _ => by
    split_ifs with h
    · exact Nat.choose_pos h
    · exact Nat.zero_le _)
