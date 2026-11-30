-- Prove2me | solution 1 for FourBlockIP.Lemma6.exact_penalty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:19:14.134435+00:00
-- url     : https://prove2.me/submissions/21fd8278-895e-4575-a1ea-3cf8968f1a0e

import Mathlib

theorem solution {ι : Type} (T : Finset ι) (v : ι → ℝ) (k : ι → ℕ) :
    ∃ α : ℝ, 0 < α ∧
      (∀ a ∈ T, ∀ b ∈ T, k a < k b → v a + α * k a < v b + α * k b) ∧
      ∀ a ∈ T, (∀ b ∈ T, v a + α * k a ≤ v b + α * k b) →
        (∃ b ∈ T, k b = 0) → k a = 0 ∧ ∀ b ∈ T, k b = 0 → v a ≤ v b := by
  set S := ∑ a ∈ T, |v a| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun a _ => abs_nonneg _)
  have hle : ∀ a ∈ T, |v a| ≤ S := fun a ha =>
    Finset.single_le_sum (f := fun a => |v a|) (fun a _ => abs_nonneg _) ha
  have hstrict : ∀ a ∈ T, ∀ b ∈ T, k a < k b →
      v a + (2 * S + 1) * k a < v b + (2 * S + 1) * k b := by
    intro a ha b hb hab
    have h1 : (k a : ℝ) + 1 ≤ k b := by exact_mod_cast hab
    have ha' := abs_le.1 (hle a ha)
    have hb' := abs_le.1 (hle b hb)
    nlinarith
  refine ⟨2 * S + 1, by linarith, hstrict, fun a ha hmin ⟨b, hb, hb0⟩ => ?_⟩
  have hka : k a = 0 := by
    by_contra hne
    have := hstrict b hb a ha (by omega)
    linarith [hmin b hb]
  refine ⟨hka, fun c hc hc0 => ?_⟩
  have := hmin c hc
  rw [hka, hc0] at this
  simpa using this
