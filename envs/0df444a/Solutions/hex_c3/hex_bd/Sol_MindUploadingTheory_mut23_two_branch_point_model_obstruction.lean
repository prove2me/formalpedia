-- Prove2me | solution 1 for MindUploadingTheory.mut23_two_branch_point_model_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:13:58.777052+00:00
-- url     : https://prove2.me/submissions/05cfa11d-b2fa-4bdb-b2ec-0fe816592512

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_8f.hex_8d.Def_MUT_PassiveModalReduction
open scoped BigOperators
open MeasureTheory Set Filter

open MindUploadingTheory

theorem solution (g : ℝ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hlt : ε < 1/4) :
    let x : Fin 2 → ℝ := ![1,0]
    let y : Fin 2 → ℝ := ![1/2,1/2]
    MUT_TwoBranchTotal x = MUT_TwoBranchTotal y ∧
    MUT_TwoBranchActive x - MUT_TwoBranchActive y = 1/2 ∧
    ¬ (|g (MUT_TwoBranchTotal x) - MUT_TwoBranchActive x| ≤ ε ∧
       |g (MUT_TwoBranchTotal y) - MUT_TwoBranchActive y| ≤ ε) := by
  let x : Fin 2 → ℝ := ![1,0]
  let y : Fin 2 → ℝ := ![1/2,1/2]
  have hx : MUT_TwoBranchActive x = 1/2 := by
    norm_num [x, MUT_TwoBranchActive, max_def]
  have hy : MUT_TwoBranchActive y = 0 := by
    norm_num [y, MUT_TwoBranchActive]
  have he : MUT_TwoBranchTotal x = MUT_TwoBranchTotal y := by
    norm_num [x, y, MUT_TwoBranchTotal]
  refine ⟨he, ?_, ?_⟩
  · exact show MUT_TwoBranchActive x - MUT_TwoBranchActive y = 1/2 by rw [hx, hy, sub_zero]
  · rintro ⟨h₁, h₂⟩
    have hl : -ε ≤ g (MUT_TwoBranchTotal x) - MUT_TwoBranchActive x := (abs_le.mp h₁).1
    have hu : g (MUT_TwoBranchTotal y) - MUT_TwoBranchActive y ≤ ε := (abs_le.mp h₂).2
    rw [he, hx] at hl
    rw [hy] at hu
    linarith
