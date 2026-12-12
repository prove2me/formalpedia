-- Prove2me | solution 2 for MacWilliamsChi2Coding.kl_chi2_q_ge_3_weight1_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:38:33.623666+00:00
-- url     : https://prove2.me/submissions/91e88986-02a9-4158-83a3-4f3ad5f64886

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (q : Nat) (hq : 3 ≤ q) :
    ∃ a b : Nat, 1 ≤ a ∧ a < q ∧ 1 ≤ b ∧ b < q ∧ a ≠ b :=
  ⟨1, 2, by omega, by omega, by omega, by omega, by omega⟩
