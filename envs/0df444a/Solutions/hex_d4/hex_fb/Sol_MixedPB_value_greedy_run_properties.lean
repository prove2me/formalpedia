-- Prove2me | solution 1 for MixedPB.value_greedy_run_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:14:20.071668+00:00
-- url     : https://prove2.me/submissions/d557ee58-aef4-439e-80b1-70562f5470df

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B : ℝ) (S T : Finset P)
    (h : ValueGreedyRun I μ B S T) :
    S ⊆ T ∧ (costSet I S ≤ B → costSet I T ≤ B) ∧ ExhaustiveAt I B T ∧
      (ExhaustiveAt I B S → T = S) := by
  induction h with
  | stop S hstop => exact ⟨le_rfl, id, hstop, fun _ => rfl⟩
  | step S T p haff hmax hrest ih =>
    obtain ⟨hsub, hcost, hexh, _⟩ := ih
    refine ⟨(Finset.subset_insert p S).trans hsub, fun _ => hcost ?_, hexh, fun hS => ?_⟩
    · have h2 := haff.2
      unfold costSet at h2 ⊢; rw [Finset.sum_insert haff.1]; linarith
    · exact absurd haff.2 (not_le.mpr (hS p haff.1))
