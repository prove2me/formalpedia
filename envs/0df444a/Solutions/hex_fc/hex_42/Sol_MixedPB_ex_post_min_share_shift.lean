-- Prove2me | solution 1 for MixedPB.ex_post_min_share_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:44:14.710824+00:00
-- url     : https://prove2.me/submissions/4b654ad4-2cda-40cc-825d-78b8e9a5c607

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (x : ℕ) (π b bx : Fin n → ℝ) (s : ℝ)
    (hpost : IsExPostIncrease I P₀ α β x π b bx)
    (hs : IsMinimumVoterBudgetShare I π b s) :
    IsMinimumVoterBudgetShare I π bx (s + (x : ℝ) * β / I.budget) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  obtain ⟨-, rfl⟩ := hpost
  obtain ⟨L, ⟨hle, k, hk⟩, rfl⟩ := hs
  refine ⟨L + (x : ℝ) * β / n, ⟨fun i => ?_, k, ?_⟩, ?_⟩
  · have := hle i; simp only; linarith
  · simp only; linarith
  · field_simp
