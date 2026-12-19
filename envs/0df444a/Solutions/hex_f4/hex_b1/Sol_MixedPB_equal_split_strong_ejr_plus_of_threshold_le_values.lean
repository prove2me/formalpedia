-- Prove2me | solution 1 for MixedPB.equal_split_strong_ejr_plus_of_threshold_le_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:32:31.688714+00:00
-- url     : https://prove2.me/submissions/c551a15d-c29d-458f-9cca-05b822dfb113

import Theorems.hex_f4.hex_cf.Thm_MixedPB_theorem_5_value_based_strong_ejr_plus
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αE vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hES : IsEqualSplitPayment I pre π)
    (hthr : IsThresholdValue I G.μ B_MES pre vstar)
    (hv : ∀ p ∈ pre, vstar ≤ projectValue I G.μ p)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hprinted : α ≤ αE)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G αE final := by
  have key : ∀ p, G.μ p / projectValue I G.μ p = I.cost p / (supporters I p).card := by
    intro p
    have hN : (0 : ℝ) < (supporters I p).card := by
      exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)
    have := G.positive p; have := I.cost_pos p
    unfold projectValue; field_simp
  have hVB : IsValueBasedPayment I G.μ B_MES pre π vstar := by
    refine ⟨G.positive, hthr, ?_⟩
    rw [hES]
    funext i
    unfold equalSplitPayment valueBasedPayment
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [max_eq_left (hv p (Finset.mem_inter.1 hp).1), key]
  exact theorem_5_value_based_strong_ejr_plus I G rules budgets initial final R B_MES α αE vstar
    pre mesOut π b hmix hstage hshare hprofile hVB hmin hprinted hmes
