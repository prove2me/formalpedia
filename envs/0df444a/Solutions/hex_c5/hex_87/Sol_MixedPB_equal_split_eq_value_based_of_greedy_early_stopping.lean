-- Prove2me | solution 1 for MixedPB.equal_split_eq_value_based_of_greedy_early_stopping
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:02:04.596681+00:00
-- url     : https://prove2.me/submissions/96a1a62c-8024-48b1-8e37-257c6b11044d

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G B_MES : ℝ) (P₀ : Finset P)
    (hgreedy : IsGreedyOutcome I .earlyStopping B_G ∅ P₀)
    (vstar : ℝ) (hv : IsThresholdValue I I.cost B_MES P₀ vstar) :
    valueBasedPayment I I.cost P₀ vstar = equalSplitPayment I P₀ := by
  classical
  -- invariant: every selected project has at least the support of every unselected one
  have inv : ∀ S T : Finset P, GreedyRun I B_G .earlyStopping S T →
      (∀ p ∈ S, ∀ q ∉ S, (supporters I q).card ≤ (supporters I p).card) →
      (∀ p ∈ T, ∀ q ∉ T, (supporters I q).card ≤ (supporters I p).card) := by
    intro S T hrun
    induction hrun with
    | stop S _ => exact id
    | stop_early S _ _ _ _ => exact id
    | step_standard _ _ _ hv' _ _ => exact absurd hv' (by decide)
    | step_early S T p _ hmax _ _ ih =>
      intro hS
      apply ih
      intro a ha q hq
      rw [Finset.mem_insert] at ha hq
      push Not at hq
      rcases ha with rfl | ha
      · exact hmax.2 q hq.2
      · exact hS a ha q hq.2
  have hinv := inv _ _ hgreedy (by simp)
  have hval : ∀ q, projectValue I I.cost q = (supporters I q).card := by
    intro q
    have := (I.cost_pos q).ne'
    unfold projectValue; field_simp
  have hcard_pos : ∀ q, (0 : ℝ) < (supporters I q).card := by
    intro q
    have : (supporters I q).Nonempty := by simpa [supporters] using I.support_nonempty q
    exact_mod_cast this.card_pos
  have hle : ∀ p ∈ P₀, vstar ≤ (supporters I p).card := by
    intro p hp
    rcases hv with ⟨_, rfl⟩ | ⟨⟨q, ⟨hq, _⟩, hqv⟩, _⟩
    · exact (hcard_pos p).le
    · rw [← hqv, hval]
      exact_mod_cast hinv p hp q hq
  funext i
  unfold valueBasedPayment equalSplitPayment
  apply Finset.sum_congr rfl
  intro p hp
  rw [hval, max_eq_left (hle p (Finset.mem_inter.mp hp).1)]
