-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_half_ejr1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:49:43.418632+00:00
-- url     : https://prove2.me/submissions/963841fd-02b6-46cd-8764-856bac9498f3

import Theorems.hex_f7.hex_83.Thm_MixedPB_theorem_3_equal_split_half_ejr_plus_up_to_one_project
import Theorems.hex_2b.hex_80.Thm_MixedPB_ejr_plus_k_one_iff_and_antitone
import Theorems.hex_2a.hex_68.Thm_MixedPB_ejr_plus_implies_ejr1

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJR1 I (αE * (1 / 2)) Pstar :=
  ejr_plus_implies_ejr1 I _ Pstar
    ((ejr_plus_k_one_iff_and_antitone I (αE * (1 / 2)) (αE * (1 / 2)) 1 1 Pstar).1.1
      (theorem_3_equal_split_half_ejr_plus_up_to_one_project I v B_G hBG pre Pstar α αE π b
        hgreedy hequal hprofile hmin hmes))
