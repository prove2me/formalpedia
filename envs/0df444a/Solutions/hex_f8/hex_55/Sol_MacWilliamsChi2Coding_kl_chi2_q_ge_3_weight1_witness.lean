-- Prove2me | solution 1 for MacWilliamsChi2Coding.kl_chi2_q_ge_3_weight1_witness
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:37:58.399035+00:00
-- url     : https://prove2.me/submissions/f5eddccf-e5d5-482c-a46c-5c99946af4a1

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (q : Nat) (hq : 3 ≤ q) :
    ∃ a b : Nat, 1 ≤ a ∧ a < q ∧ 1 ≤ b ∧ b < q ∧ a ≠ b := by
  exact ⟨1, 2, by omega⟩
