-- Prove2me | solution 1 for IDPDilation.claim_25_1_zero_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:27:46.040128+00:00
-- url     : https://prove2.me/submissions/ba315f65-c9eb-4f0e-a111-bf4962ffbd61

import Mathlib

theorem solution {p n d : ℕ} (B : Matrix (Fin p) (Fin n) ℤ) (σ : Fin d → Fin n)
    (hσ : Function.Injective σ) (z : Fin d → ℕ) (x : Fin n → ℕ) (hz : ∀ i, z i ≤ x (σ i)) :
    ∃ xh : Fin n → ℕ, (∀ j, xh j ≤ x j) ∧ (∀ j, (∀ i, σ i ≠ j) → xh j = 0) ∧
      ∀ r, ∑ j, B r j * (xh j : ℤ) = ∑ i, B r (σ i) * (z i : ℤ) := by
  classical
  refine ⟨fun κ => ∑ i, if σ i = κ then z i else 0, ?_, ?_, ?_⟩
  · intro κ
    by_cases h : ∃ i, σ i = κ
    · obtain ⟨i0, rfl⟩ := h
      have : (∑ i, if σ i = σ i0 then z i else 0) = z i0 := by
        simp only [hσ.eq_iff]; simp
      simp only [this]; exact hz i0
    · push Not at h
      simp [h]
  · intro j hj
    simp [hj]
  · intro r
    push_cast [Nat.cast_sum, Nat.cast_ite]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
