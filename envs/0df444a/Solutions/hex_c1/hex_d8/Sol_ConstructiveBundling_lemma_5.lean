-- Prove2me | solution 1 for ConstructiveBundling.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:58:57.620988+00:00
-- url     : https://prove2.me/submissions/4105c2e6-5b09-4f4d-ad9f-676f7bb6dad5

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

open ConstructiveBundling

theorem solution (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : Function.Injective x) :
    ¬ ∃ Λ : Matrix (Fin n) (Fin n) ℝ, (∀ i j, Λ i j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, Λ i i ≠ 1) ∧
      (∀ i, ∑ j, Λ i j = 1) ∧ ∀ i, x i ≤ ∑ j, Λ i j * x j := by
  rintro ⟨Λ, hΛ, hdiag, hsum, hle⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image x ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hp : ∃ j, j ≠ i ∧ 0 < Λ i j := by
    by_contra! h
    apply hdiag i
    rw [← hsum i, Finset.sum_eq_single i]
    · exact fun j _ hji => le_antisymm (h j hji) (hΛ i j).1
    · simp
  obtain ⟨j, hji, hj⟩ := hp
  apply (not_lt_of_ge (hle i))
  calc
    _ < ∑ k, Λ i k * x i := by
      apply Finset.sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (hi k hk) (hΛ i k).1)
      exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left
        (lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hx.ne hji)) hj⟩
    _ = x i := by rw [← Finset.sum_mul, hsum, one_mul]
