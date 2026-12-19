-- Prove2me | solution 1 for MixedPB.equal_split_ejr_plus_of_voter_thresholds_le_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:06:50.435968+00:00
-- url     : https://prove2.me/submissions/c5e3e265-d6b1-4dfd-b9fb-7cc01596abc6

import Theorems.hex_56.hex_f5.Thm_MixedPB_equal_split_strong_ejr_plus_of_voter_thresholds_le_values
import Theorems.hex_bc.hex_66.Thm_MixedPB_strongEJRPlus_cost_implies_ejrPlus

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αE : ℝ)
    (pre mesOut : Finset P) (π b w : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hES : IsEqualSplitPayment I pre π)
    (hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p ∧
          projectValue I I.cost p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre q →
          projectValue I I.cost q ≤ w i))
    (hle : ∀ i, ∀ q ∈ pre ∩ I.approvals i, w i ≤ projectValue I I.cost q)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αE final :=
  strongEJRPlus_cost_implies_ejrPlus I αE final
    (equal_split_strong_ejr_plus_of_voter_thresholds_le_values I ⟨I.cost, I.cost_pos⟩ rules
      budgets initial final R B_MES α αE pre mesOut π b w hmix hstage hshare hprofile hES hw hle
      hmin hmes)
