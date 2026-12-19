-- Prove2me | solution 1 for MixedPB.greedy_cc_multiwinner_pjr_fails_by_factor_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:35:46.98215+00:00
-- url     : https://prove2.me/submissions/b85a5e6c-86a4-47d6-b8f5-ad58f9a41e25

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB Finset

namespace GCCMWFail

noncomputable def I0 (k : ℕ) (hk : 1 ≤ k) : Instance 1 (Fin k) where
  budget := k
  approvals := fun _ => univ
  cost := fun _ => 1
  n_pos := by norm_num
  budget_pos := by exact_mod_cast hk
  cost_pos := fun _ => one_pos
  support_nonempty := fun _ => ⟨0, by simp⟩

lemma cost_set {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin k)) : costSet (I0 k hk) S = S.card := by
  unfold costSet; simp [I0]

lemma run_shape {k : ℕ} (hk : 1 ≤ k) (Q : Finset (Fin k))
    (h : GreedyCCRun (I0 k hk) (I0 k hk).budget ∅ Q) : ∃ p, Q = {p} := by
  cases h with
  | stop _ hstop =>
    exfalso
    rcases hstop with hex | hall
    · have := hex ⟨0, by omega⟩ (by simp)
      rw [cost_set] at this
      have hB : (I0 k hk).budget = k := rfl
      have hc : (I0 k hk).cost ⟨0, by omega⟩ = 1 := rfl
      rw [hB, hc] at this
      simp at this
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    · obtain ⟨x, hx⟩ := hall 0
      simp at hx
  | step _ _ p _ _ _ hrest =>
    refine ⟨p, ?_⟩
    cases hrest with
    | stop _ _ => simp
    | step _ _ q hunrep _ _ _ =>
      exfalso
      obtain ⟨i, hi⟩ := hunrep
      have : p ∈ (I0 k hk).approvals i ∩ insert p ∅ := by simp [I0]
      rw [hi] at this; simp at this

lemma run_exists {k : ℕ} (hk : 1 ≤ k) :
    GreedyCCRun (I0 k hk) (I0 k hk).budget ∅ {⟨0, by omega⟩} := by
  have e : ({⟨0, by omega⟩} : Finset (Fin k)) = insert ⟨0, by omega⟩ ∅ := by simp
  rw [e]
  refine GreedyCCRun.step ∅ _ ⟨0, by omega⟩ ⟨0, by simp⟩ ⟨by simp, ?_⟩ ?_ ?_
  · rw [cost_set]
    have hB : (I0 k hk).budget = k := rfl
    have hc : (I0 k hk).cost ⟨0, by omega⟩ = 1 := rfl
    rw [hB, hc]; simp; exact_mod_cast hk
  · intro q _
    unfold greedyCCScore
    simp [I0, supporters]
  · refine GreedyCCRun.stop _ (Or.inr ?_)
    intro i
    exact ⟨⟨0, by omega⟩, by simp [I0]⟩

end GCCMWFail

open GCCMWFail in
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ p, I.cost p = 1) ∧ I.budget = k ∧
      (∃ Q, IsGreedyCCOutcome I I.budget ∅ Q) ∧
      ∀ Q, IsGreedyCCOutcome I I.budget ∅ Q →
        ∃ N' : Finset (Fin n),
          (k : ℝ) * n ≤ N'.card * I.budget ∧ k ≤ (commonApproved I N').card ∧
          (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i).card = 1 := by
  refine ⟨1, k, I0 k hk, fun _ => rfl, rfl, ⟨_, run_exists hk⟩, ?_⟩
  intro Q hQ
  obtain ⟨p, rfl⟩ := run_shape hk Q hQ
  refine ⟨univ, ?_, ?_, ?_⟩
  · have hB : (I0 k hk).budget = k := rfl
    rw [hB]; simp
  · have : commonApproved (I0 k hk) univ = univ := by
      ext q; simp [commonApproved, I0]
    rw [this, card_univ, Fintype.card_fin]
  · rw [card_eq_one]
    exact ⟨p, by ext q; simp [I0]⟩
