-- Prove2me | solution 1 for MixedPB.greedy_early_stopping_below_standard
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:28:06.105959+00:00
-- url     : https://prove2.me/submissions/1e69af6d-712b-48c2-b507-b67d27c449c5

import Theorems.hex_d7.hex_f3.Thm_MixedPB_exists_greedy_outcome

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ T : Finset P)
    (h : IsGreedyOutcome I .earlyStopping B_G P₀ T) :
    ∃ T', IsGreedyOutcome I .standard B_G P₀ T' ∧ T ⊆ T' ∧
      costSet I T ≤ costSet I T' ∧ welfare I T ≤ welfare I T' := by
  classical
  have mono : ∀ v S U, GreedyRun I B_G v S U → S ⊆ U := by
    intro v S U h
    induction h with
    | stop _ _ => exact subset_rfl
    | stop_early _ _ _ _ _ => exact subset_rfl
    | step_standard S U p _ _ _ ih => exact (Finset.subset_insert p S).trans ih
    | step_early S U p _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih
  have key : ∀ S U, GreedyRun I B_G .earlyStopping S U →
      ∃ T', GreedyRun I B_G .standard S T' ∧ U ⊆ T' := by
    intro S U h
    induction h with
    | stop S hex => exact ⟨S, GreedyRun.stop S hex, subset_rfl⟩
    | stop_early S _ _ _ _ =>
      obtain ⟨T', hT'⟩ := exists_greedy_outcome I B_G S
      exact ⟨T', hT', mono _ _ _ hT'⟩
    | step_standard _ _ _ hv _ _ => exact absurd hv (by decide)
    | step_early S U p _ hmax haff _ ih =>
      obtain ⟨T', hT', hsub⟩ := ih
      refine ⟨T', GreedyRun.step_standard S T' p rfl ⟨⟨hmax.1, haff⟩, ?_⟩ hT', hsub⟩
      intro q hq
      exact hmax.2 q hq.1
  obtain ⟨T', hT', hsub⟩ := key _ _ h
  have hcost : ∀ A C : Finset P, A ⊆ C → costSet I A ≤ costSet I C := fun A C hAC =>
    Finset.sum_le_sum_of_subset_of_nonneg hAC (fun p _ _ => (I.cost_pos p).le)
  refine ⟨T', hT', hsub, hcost _ _ hsub, ?_⟩
  unfold welfare costSatisfaction
  exact Finset.sum_le_sum fun i _ => hcost _ _ (Finset.inter_subset_inter_right hsub)
