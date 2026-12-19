-- Prove2me | solution 1 for MixedPB.equal_split_ejr_plus_of_threshold_le_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:31:09.254821+00:00
-- url     : https://prove2.me/submissions/120a8db1-d127-4f82-babd-79b361088da4

import Theorems.hex_e2.hex_01.Thm_MixedPB_theorem_2_value_based_ejr_plus
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αE vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hES : IsEqualSplitPayment I pre π)
    (hthr : IsThresholdValue I I.cost B_MES pre vstar)
    (hv : ∀ p ∈ pre, vstar ≤ projectValue I I.cost p)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hprinted : α ≤ αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αE final := by
  have hval : ∀ p, projectValue I I.cost p = (supporters I p).card := fun p => by
    unfold projectValue; field_simp [(I.cost_pos p).ne']
  have hVB : IsValueBasedPayment I I.cost B_MES pre π vstar := by
    refine ⟨fun p => I.cost_pos p, hthr, ?_⟩
    rw [hES]
    funext i
    unfold equalSplitPayment valueBasedPayment
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [max_eq_left (hv p (Finset.mem_inter.1 hp).1), hval]
  exact theorem_2_value_based_ejr_plus I rules budgets initial final R B_MES α αE vstar pre
    mesOut π b hmix hstage hshare hprofile hVB hmin hprinted hmes
