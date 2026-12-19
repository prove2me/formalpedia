-- Prove2me | solution 1 for MixedPB.greedy_low_support_picks_cost_lt_rejected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:21:21.465928+00:00
-- url     : https://prove2.me/submissions/8c2b7275-1778-4369-ba53-9e023bfa6f48

import Theorems.hex_26.hex_a1.Thm_MixedPB_greedy_rejection_witness
import Theorems.hex_dc.hex_8c.Thm_MixedPB_greedy_outcome_feasible

set_option autoImplicit false

namespace MixedPB.GreedyLow

open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem early_run (I : Instance n P) (B_G : ℝ) (S T : Finset P)
    (h : GreedyRun I B_G .earlyStopping S T) (p : P) :
    S ⊆ T ∧ (p ∉ T → ∀ q ∈ T \ S, (supporters I p).card ≤ (supporters I q).card) := by
  induction h with
  | stop S _ => exact ⟨le_rfl, fun _ q hq => by simp at hq⟩
  | stop_early S p0 _ _ _ => exact ⟨le_rfl, fun _ q hq => by simp at hq⟩
  | step_standard S T p0 hv _ _ _ => exact absurd hv (by decide)
  | step_early S T p0 _ hmax _ _ ih =>
    obtain ⟨hsub, hih⟩ := ih
    have hST : S ⊆ T := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    refine ⟨hST, fun hpT q hq => ?_⟩
    have hp0T : p0 ∈ T := hsub (Finset.mem_insert_self _ _)
    have hpS : p ∉ S := fun h' => hpT (hST h')
    have hle : (supporters I p).card ≤ (supporters I p0).card := hmax.2 p hpS
    rw [Finset.mem_sdiff] at hq
    by_cases hq0 : q = p0
    · subst hq0; exact hle
    · exact hih hpT q (Finset.mem_sdiff.2 ⟨hq.1, by
        rw [Finset.mem_insert]; push Not; exact ⟨hq0, hq.2⟩⟩)

theorem costSet_nonneg' (I : Instance n P) (S : Finset P) : 0 ≤ costSet I S :=
  Finset.sum_nonneg fun q _ => (I.cost_pos q).le

end MixedPB.GreedyLow

open MixedPB MixedPB.GreedyLow in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (S₀ T : Finset P)
    (h : IsGreedyOutcome I v B_G S₀ T) (h0 : costSet I S₀ ≤ B_G) (p : P) (hp : p ∉ T) :
    costSet I ((T \ S₀).filter fun q => (supporters I q).card < (supporters I p).card) <
      I.cost p := by
  cases v with
  | earlyStopping =>
    obtain ⟨_, hall⟩ := early_run I B_G S₀ T h p
    have hempty : ((T \ S₀).filter fun q => (supporters I q).card < (supporters I p).card) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hq
      exact hall hp q hq
    rw [hempty]
    simp [costSet, I.cost_pos p]
  | standard =>
    obtain ⟨P', hS0, hPT, hbig, hlt⟩ := greedy_rejection_witness I B_G S₀ T h p hp
    have hfeas := (greedy_outcome_feasible I .standard B_G S₀ T h h0).1
    set Low := (T \ S₀).filter fun q => (supporters I q).card < (supporters I p).card
    have hdisj : Disjoint Low P' := by
      rw [Finset.disjoint_left]
      intro q hqL hqP
      rw [Finset.mem_filter, Finset.mem_sdiff] at hqL
      have := hbig q (Finset.mem_sdiff.2 ⟨hqP, hqL.1.2⟩)
      omega
    have hsub : Low ∪ P' ⊆ T := Finset.union_subset
      (fun q hq => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hq).1).1) hPT
    have hle : costSet I (Low ∪ P') ≤ costSet I T :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => (I.cost_pos q).le
    have hunion : costSet I (Low ∪ P') = costSet I Low + costSet I P' := by
      unfold costSet; rw [Finset.sum_union hdisj]
    linarith
