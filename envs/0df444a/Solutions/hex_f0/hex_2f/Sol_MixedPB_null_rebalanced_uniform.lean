-- Prove2me | solution 1 for MixedPB.null_rebalanced_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:25.707797+00:00
-- url     : https://prove2.me/submissions/b120cd6d-07a7-42af-a5eb-c0d1982e2c8e

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (b : Fin n → ℝ)
    (hb : IsRebalanced I α (fun _ => 0) b) (i : Fin n) :
    b i = α * I.budget / n := by
  obtain ⟨⟨hb0, hsum⟩, L2, ⟨hL2, -⟩, hopt⟩ := hb
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  set u : ℝ := α * I.budget / n with hu
  have hprof : BudgetProfile I α (fun _ => u) := by
    refine ⟨fun _ => div_nonneg (mul_nonneg hα I.budget_pos.le) hn.le, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu]
    field_simp
  have i0 : Fin n := ⟨0, I.n_pos⟩
  have hmin : IsMinimumEndowment (fun _ => (0 : ℝ)) (fun _ => u) u :=
    ⟨fun _ => by simp, i0, by simp⟩
  have h1 : u ≤ L2 := hopt _ _ hprof hmin
  have hge : ∀ j, u ≤ b j := fun j => by have := hL2 j; simp only [zero_add] at this; linarith
  -- all budgets are at least the average and sum to n times the average
  have hsum' : ∑ j, (b j - u) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu]
    field_simp; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.2 (hge j))).1 hsum' i
    (Finset.mem_univ _)
  linarith
