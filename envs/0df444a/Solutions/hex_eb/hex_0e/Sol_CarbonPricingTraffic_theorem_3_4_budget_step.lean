-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_4_budget_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:03.429067+00:00
-- url     : https://prove2.me/submissions/2912e17d-8ae0-4e44-878c-95585920ab79

import Mathlib

theorem solution {J : Type} [Fintype J] (Gx Gy Gxy α β B lam M : J → ℝ) (T D : ℝ)
    (hα : ∀ j, 0 < α j) (hβ : ∀ j, β j < 1) (hδ : ∀ j, Gy j < B j) (hlam : ∀ j, 0 ≤ lam j)
    (hM : ∀ j, D / (α j * (B j - Gy j)) < M j)
    (h5 : ∀ j, 0 ≤ lam j * (Gx j - α j / (1 - β j) * B j))
    (hsat : ∀ j, α j / (1 - β j) * B j < Gx j → lam j = M j)
    (hVI : ∑ j, lam j * (Gx j - Gxy j) ≤ T) (hT : T ≤ D)
    (hsm : ∀ j, Gxy j ≤ α j * Gy j + β j * Gx j) :
    (∀ j, lam j ≤ D / (α j * (B j - Gy j))) ∧ ∀ j, Gx j ≤ α j / (1 - β j) * B j := by
  have hlow : ∀ j, lam j * (α j * (B j - Gy j)) ≤ lam j * (Gx j - Gxy j) := by
    intro j
    have h1b : 0 < 1 - β j := by linarith [hβ j]
    have key : lam j * (Gx j - α j / (1 - β j) * B j) * (1 - β j)
        = lam j * ((1 - β j) * Gx j - α j * B j) := by
      field_simp
    have hpos : 0 ≤ lam j * ((1 - β j) * Gx j - α j * B j) := by
      rw [← key]; exact mul_nonneg (h5 j) h1b.le
    have hs := mul_le_mul_of_nonneg_left (hsm j) (hlam j)
    nlinarith
  have hsum : ∑ j, lam j * (α j * (B j - Gy j)) ≤ D :=
    ((Finset.sum_le_sum fun j _ => hlow j).trans hVI).trans hT
  have hterm : ∀ j, 0 ≤ lam j * (α j * (B j - Gy j)) := fun j =>
    mul_nonneg (hlam j) (mul_nonneg (hα j).le (by linarith [hδ j]))
  have hbound : ∀ j, lam j ≤ D / (α j * (B j - Gy j)) := by
    intro j
    have hpos : 0 < α j * (B j - Gy j) := mul_pos (hα j) (by linarith [hδ j])
    rw [le_div_iff₀ hpos]
    exact (Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ j)).trans hsum
  refine ⟨hbound, fun j => ?_⟩
  by_contra h
  push Not at h
  have := hsat j h
  linarith [hbound j, hM j]
