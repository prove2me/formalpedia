-- Prove2me | solution 1 for MixedPB.mixed_execution_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:33:10.575361+00:00
-- url     : https://prove2.me/submissions/2bd81dda-a591-46e7-b840-1d04adc92f77

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB
namespace MixedFeas

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem run_feasible (I : Instance n P) {rules : List (VotingRule n P)} {budgets : List ℝ}
    {S U : Finset P} (h : MixedRun I rules budgets S U)
    (hrules : ∀ R ∈ rules, IsVotingRule R)
    (hpos : ∀ B ∈ budgets, 0 < B ∧ B ≤ I.budget)
    (hpw : budgets.Pairwise (· ≤ ·))
    (hS : ∀ B, budgets.head? = some B → costSet I S ≤ B) :
    S ⊆ U ∧ ∀ B, budgets.getLast? = some B → costSet I U ≤ B := by
  induction h with
  | nil S => exact ⟨subset_rfl, fun B hB => by simp at hB⟩
  | cons R B rs bs S T U hstep hrest ih =>
    have hB := hpos B (by simp)
    have hadm : AdmissibleRuleInput I B S := ⟨hB.1, hB.2, hS B rfl⟩
    obtain ⟨hST, hTB⟩ := hrules R (by simp) I B S hadm
    rw [← hstep] at hST hTB
    have hpw' := List.pairwise_cons.1 hpw
    obtain ⟨hTU, hlast⟩ := ih (fun R' hR' => hrules R' (by simp [hR']))
      (fun B' hB' => hpos B' (by simp [hB'])) hpw'.2
      (fun B' hB' => le_trans hTB (hpw'.1 B' (List.mem_of_mem_head? hB')))
    refine ⟨hST.trans hTU, fun B' hB' => ?_⟩
    cases bs with
    | nil =>
      cases hrest with
      | nil => simp at hB'; subst hB'; exact hTB
    | cons B'' bs' =>
      exact hlast B' (by simpa using hB')

end MixedFeas
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (P₀ Pstar : Finset P) (h : IsMixedExecution I rules budgets P₀ Pstar) :
    P₀ ⊆ Pstar ∧ ∀ B, budgets.getLast? = some B → costSet I Pstar ≤ B := by
  obtain ⟨-, ⟨-, hpos, hpw⟩, hrules, hhead, hrun⟩ := h
  exact MixedPB.MixedFeas.run_feasible I hrun hrules hpos hpw hhead
