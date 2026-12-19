-- Prove2me | solution 1 for MixedPB.greedy_cc_and_seq_phragmen_affordable_consensus_project_not_sufficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:43:11.150385+00:00
-- url     : https://prove2.me/submissions/3a0dcdef-97d3-4fd1-84d6-53c09b75d5d4

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

set_option autoImplicit false

namespace MixedPB
namespace ConsensusNotEnough

/-- Project 0 costs `9/10` and is approved by voter 0 only; project 1 costs `2` and is
approved by both voters; the budget is `2`. -/
noncomputable def inst : Instance 2 (Fin 2) where
  budget := 2
  approvals := ![{0, 1}, {1}]
  cost := ![9 / 10, 2]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma appr : inst.approvals = ![{0, 1}, {1}] := rfl
lemma c0 : inst.cost 0 = 9 / 10 := rfl
lemma c1 : inst.cost 1 = 2 := rfl
lemma bud : inst.budget = 2 := rfl

lemma sup0 : supporters inst 0 = {0} := by simp only [supporters, appr]; decide
lemma sup1 : supporters inst 1 = Finset.univ := by simp only [supporters, appr]; decide

lemma cs (S : Finset (Fin 2)) : costSet inst S =
    (if (0 : Fin 2) ∈ S then 9 / 10 else 0) + (if (1 : Fin 2) ∈ S then 2 else 0) := by
  unfold costSet
  have h : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_lhs => rw [h]
  rw [Finset.sum_filter, Fin.sum_univ_two]
  simp [c0, c1]

lemma aff0 : AffordableAt inst inst.budget ∅ 0 := ⟨by simp, by rw [cs, c0, bud]; norm_num⟩
lemma aff1 : AffordableAt inst inst.budget ∅ 1 := ⟨by simp, by rw [cs, c1, bud]; norm_num⟩

lemma exh0 : ExhaustiveAt inst inst.budget {0} := by
  intro p hp
  fin_cases p
  · simp at hp
  · rw [cs, bud]; simp [c1]

lemma unrep : inst.approvals 1 ∩ {0} = ∅ := by rw [appr]; decide

lemma score0 : greedyCCScore inst ∅ 0 = 10 / 9 := by
  unfold greedyCCScore
  rw [sup0, c0]; simp

lemma score1 : greedyCCScore inst ∅ 1 = 1 := by
  unfold greedyCCScore
  rw [sup1, c1]; simp

lemma gcc_run : GreedyCCRun inst inst.budget ∅ {0} := by
  refine GreedyCCRun.step ∅ {0} 0 ⟨1, by simp⟩ aff0 ?_ (GreedyCCRun.stop _ (Or.inl exh0))
  intro q _
  fin_cases q
  · exact le_rfl
  · simp only [Fin.mk_one, Fin.isValue]
    rw [score0, score1]; norm_num

lemma earned0 (s : ℝ) : phragmenEarned inst (fun _ => 0) 0 s = max 0 s := by
  unfold phragmenEarned; rw [sup0]; simp

lemma earned1 (s : ℝ) : phragmenEarned inst (fun _ => 0) 1 s = 2 * max 0 s := by
  unfold phragmenEarned; rw [sup1]; simp

lemma phrag_run : SeqPhragmenRun inst inst.budget (fun _ => 0) ∅
    (phragmenUpdate inst (fun _ => 0) 0 (9 / 10)) {0} := by
  refine SeqPhragmenRun.step _ ∅ _ {0} 0 (9 / 10) aff0 ?_ ?_
    (SeqPhragmenRun.stop _ _ (Or.inl exh0))
  · rw [earned0, c0]; norm_num
  · intro q _ s hs
    fin_cases q
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [earned0, c0]
      rcases le_total s 0 with h | h
      · rw [max_eq_left h]; norm_num
      · rw [max_eq_right h]; exact hs
    · simp only [Fin.mk_one, Fin.isValue]
      rw [earned1, c1]
      rcases le_total s 0 with h | h
      · rw [max_eq_left h]; norm_num
      · rw [max_eq_right h]; linarith

end ConsensusNotEnough
end MixedPB

open MixedPB MixedPB.ConsensusNotEnough in
theorem solution :
    ∃ (I : Instance 2 (Fin 2)) (y : Fin 2),
      supporters I y = Finset.univ ∧ I.cost y ≤ I.budget ∧
      (∃ T, GreedyCCRun I I.budget ∅ T ∧ ∃ i, I.approvals i ∩ T = ∅) ∧
      (∃ ℓf T, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T ∧ ∃ i, I.approvals i ∩ T = ∅) :=
  ⟨inst, 1, sup1, by rw [c1, bud], ⟨{0}, gcc_run, 1, unrep⟩, ⟨_, {0}, phrag_run, 1, unrep⟩⟩
