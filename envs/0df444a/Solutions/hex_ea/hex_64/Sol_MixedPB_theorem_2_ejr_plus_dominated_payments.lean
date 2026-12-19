-- Prove2me | solution 1 for MixedPB.theorem_2_ejr_plus_dominated_payments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:18:42.986653+00:00
-- url     : https://prove2.me/submissions/6b916fa0-4ed3-4ee4-b1ff-030bbe60269c

import Theorems.hex_96.hex_3e.Thm_MixedPB_theorem_5_strong_ejr_plus_dominated_payments
import Theorems.hex_bc.hex_66.Thm_MixedPB_strongEJRPlus_cost_implies_ejrPlus

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV : ℝ)
    (pre mesOut : Finset P) (π b w : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p ∧
          projectValue I I.cost p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre q →
          projectValue I I.cost q ≤ w i))
    (x : Fin n → P → ℝ)
    (hx : ∀ i q, 0 ≤ x i q ∧ x i q ≤ I.cost q / max (projectValue I I.cost q) (w i))
    (hπ : π = fun i => ∑ q ∈ pre ∩ I.approvals i, x i q)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hprinted : α ≤ αV)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αV final := by
  apply strongEJRPlus_cost_implies_ejrPlus
  exact theorem_5_strong_ejr_plus_dominated_payments I ⟨I.cost, I.cost_pos⟩ rules budgets
    initial final R B_MES α αV pre mesOut π b w hmix hstage hshare hprofile hw x hx hπ hmin
    hprinted hmes
