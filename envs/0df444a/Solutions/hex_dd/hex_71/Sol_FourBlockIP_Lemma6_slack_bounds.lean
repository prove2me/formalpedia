-- Prove2me | solution 1 for FourBlockIP.Lemma6.slack_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:05:00.558931+00:00
-- url     : https://prove2.me/submissions/f952809a-8bb9-47d7-be2e-b83a8fb5b80e

import Mathlib

open Matrix

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (U σ : ℕ)
    (hU : ∀ i, ∑ j, |A i j| ≤ (U : ℤ)) (l u : Fin n → ℤ) (hσ : ∀ j, u j - l j ≤ (σ : ℤ))
    (bh : Fin m → ℤ) :
    A *ᵥ l + (bh - A *ᵥ l) = bh ∧
    ∀ (x : Fin n → ℤ) (s : Fin m → ℤ), (∀ j, l j ≤ x j ∧ x j ≤ u j) → A *ᵥ x + s = bh →
      ∀ i, |s i - (bh - A *ᵥ l) i| ≤ (U : ℤ) * σ := by
  refine ⟨by abel, fun x s hx hs i => ?_⟩
  have hsi : s i - (bh - A *ᵥ l) i = -(A *ᵥ (x - l)) i := by
    have := congrFun hs i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply, mulVec_sub]
    linarith
  rw [hsi, abs_neg]
  calc |(A *ᵥ (x - l)) i| = |∑ j, A i j * (x - l) j| := rfl
    _ ≤ ∑ j, |A i j * (x - l) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * (σ : ℤ) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [abs_mul]
        have h1 : |(x - l) j| ≤ σ := by
          simp only [Pi.sub_apply]
          rw [abs_le]; constructor <;> linarith [(hx j).1, (hx j).2, hσ j]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (∑ j, |A i j|) * σ := by rw [Finset.sum_mul]
    _ ≤ (U : ℤ) * σ := mul_le_mul_of_nonneg_right (hU i) (by positivity)
