-- Prove2me | solution 1 for MixedPB.standard_greedy_utilitarian_ratio_can_be_arbitrarily_small
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:15:51.417557+00:00
-- url     : https://prove2.me/submissions/d68673fb-c1fa-4fdc-8588-370d6bd77233

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB
namespace GreedyRatio

/-- Both voters approve project 0 (cost `δ`); only voter 0 approves project 1 (cost 1);
budget 1. -/
noncomputable def inst (δ : ℝ) (hδ : 0 < δ) : Instance 2 (Fin 2) where
  budget := 1
  approvals := ![{0, 1}, {0}]
  cost := ![δ, 1]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp [hδ]
  support_nonempty := by intro p; fin_cases p <;> decide

variable (δ : ℝ) (hδ : 0 < δ)

lemma cs (S : Finset (Fin 2)) : costSet (inst δ hδ) S =
    (if (0 : Fin 2) ∈ S then δ else 0) + (if (1 : Fin 2) ∈ S then 1 else 0) := by
  unfold costSet
  have h : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_lhs => rw [h]
  rw [Finset.sum_filter, Fin.sum_univ_two]
  simp [inst]

lemma sup0 : (supporters (inst δ hδ) 0).card = 2 := by
  unfold supporters
  rw [Finset.card_filter, Fin.sum_univ_two]
  simp [inst]

lemma sup1 : (supporters (inst δ hδ) 1).card = 1 := by
  unfold supporters
  rw [Finset.card_filter, Fin.sum_univ_two]
  simp [inst]

lemma welfare_eq (S : Finset (Fin 2)) : welfare (inst δ hδ) S =
    costSet (inst δ hδ) (S ∩ {0, 1}) + costSet (inst δ hδ) (S ∩ {0}) := by
  unfold welfare costSatisfaction
  rw [Fin.sum_univ_two]
  rfl

/-- From `{0}` the only standard Greedy outcome is `{0}`. -/
lemma run_from_zero (_hδ1 : δ < 1) (T : Finset (Fin 2))
    (h : GreedyRun (inst δ hδ) 1 .standard {0} T) : T = {0} := by
  cases h with
  | stop _ _ => rfl
  | stop_early _ _ hv _ _ => cases hv
  | step_early _ _ _ hv _ _ _ => cases hv
  | step_standard _ _ p _ hmax _ =>
      exfalso
      obtain ⟨⟨hp, hc⟩, _⟩ := hmax
      rw [cs] at hc
      have : p = 1 := by
        fin_cases p
        · simp at hp
        · rfl
      subst this
      simp at hc
      have hb : (inst δ hδ).cost 1 = 1 := rfl
      rw [hb] at hc
      linarith

lemma outcome (hδ1 : δ < 1) (Q : Finset (Fin 2))
    (h : IsGreedyOutcome (inst δ hδ) .standard (inst δ hδ).budget ∅ Q) : Q = {0} := by
  unfold IsGreedyOutcome at h
  have hb : (inst δ hδ).budget = 1 := rfl
  rw [hb] at h
  cases h with
  | stop _ hstop =>
      exfalso
      have := hstop 0 (by simp)
      rw [cs] at this
      simp at this
      have hc : (inst δ hδ).cost 0 = δ := rfl
      rw [hc] at this
      linarith
  | stop_early _ _ hv _ _ => cases hv
  | step_early _ _ _ hv _ _ _ => cases hv
  | step_standard _ _ p _ hmax hrest =>
      have hp0 : p = 0 := by
        obtain ⟨_, hm⟩ := hmax
        have h0aff : AffordableAt (inst δ hδ) 1 ∅ 0 := by
          refine ⟨by simp, ?_⟩
          rw [cs]; simp
          have hc : (inst δ hδ).cost 0 = δ := rfl
          rw [hc]; linarith
        have := hm 0 h0aff
        rw [sup0] at this
        fin_cases p
        · rfl
        · exfalso
          have h1 := sup1 δ hδ
          simp only [Fin.mk_one, Fin.isValue] at this
          omega
      subst hp0
      exact run_from_zero δ hδ hδ1 Q (by simpa using hrest)

end GreedyRatio
end MixedPB

open MixedPB MixedPB.GreedyRatio in
theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ (I : Instance 2 (Fin 2)) (Sopt : Finset (Fin 2)),
      FeasibleAt I I.budget Sopt ∧ 0 < welfare I Sopt ∧
      (∃ Q, IsGreedyOutcome I .standard I.budget ∅ Q) ∧
      ∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q → welfare I Q ≤ ε * welfare I Sopt := by
  intro ε hε
  set δ := min (ε / 2) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ2 : δ ≤ ε / 2 := min_le_left _ _
  have hw1 : welfare (inst δ hδ) {1} = 1 := by
    rw [welfare_eq, cs, cs]; simp
  have hw0 : welfare (inst δ hδ) {0} = 2 * δ := by
    rw [welfare_eq, cs, cs]; simp; ring
  have hrun : IsGreedyOutcome (inst δ hδ) .standard (inst δ hδ).budget ∅ {0} := by
    unfold IsGreedyOutcome
    have hb : (inst δ hδ).budget = 1 := rfl
    rw [hb]
    have hc0 : (inst δ hδ).cost 0 = δ := rfl
    have hc1 : (inst δ hδ).cost 1 = 1 := rfl
    refine GreedyRun.step_standard ∅ {0} 0 rfl ⟨⟨by simp, ?_⟩, ?_⟩ ?_
    · rw [cs]; simp; rw [hc0]; linarith
    · intro q _
      rw [sup0]
      fin_cases q
      · simp [sup0]
      · simp only [Fin.mk_one, Fin.isValue]; rw [sup1]; norm_num
    · refine GreedyRun.stop _ ?_
      intro p hp
      have : p = 1 := by
        fin_cases p
        · simp at hp
        · rfl
      subst this
      simp only [insert_empty_eq]
      rw [cs]; simp; rw [hc1]; linarith
  refine ⟨inst δ hδ, {1}, ?_, ?_, ⟨{0}, hrun⟩, ?_⟩
  · show costSet _ _ ≤ 1
    rw [cs]; simp
  · rw [hw1]; norm_num
  · intro Q hQ
    rw [outcome δ hδ (by linarith) Q hQ, hw0, hw1]
    linarith
