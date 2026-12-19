-- Prove2me | solution 1 for MixedPB.greedy_early_stopping_terminates_at_unaffordable_top
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:38:01.628218+00:00
-- url     : https://prove2.me/submissions/bd203a6b-8024-4722-97a9-793db6ba6133

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P)
    (htop : ∀ p, MaxSupportUnselected I P₀ p → B_G < costSet I P₀ + I.cost p) :
    ((∃ p, MaxSupportUnselected I P₀ p) → IsGreedyOutcome I .earlyStopping B_G P₀ P₀) ∧
    (∀ T, IsGreedyOutcome I .earlyStopping B_G P₀ T → T = P₀) := by
  refine ⟨fun ⟨p, hp⟩ => GreedyRun.stop_early P₀ p rfl hp (htop p hp), ?_⟩
  intro T h
  unfold IsGreedyOutcome at h
  cases h with
  | stop _ => rfl
  | stop_early _ _ _ => rfl
  | step_standard _ _ _ hv => exact absurd hv (by decide)
  | step_early _ _ p _ hmax haff _ =>
    have := htop p hmax
    linarith
