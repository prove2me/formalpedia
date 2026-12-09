-- Prove2me | solution 1 for Noba2021.Bridges.thresholdDiscountMixture
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:53:56.708996+00:00
-- url     : https://prove2.me/submissions/232f2486-bb34-49dd-b8d4-8aac9f50f3c1

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (S W : ℝ → ℝ) (a β : ℝ) (hβ : 0 < β)
    (hS : Antitone S) (hW : Antitone W)
    (hrS : ∀ x, S x ∈ Icc 0 1) (hrW : ∀ x, W x ∈ Icc 0 1)
    (hs : S a ≤ 1/β) (hw : 1/β ≤ W a) :
    ∃ p ∈ Icc (0:ℝ) 1, let D := fun x => β*((1-p)*S x + p*W x)
      Antitone D ∧ D a = 1 ∧ ∀ x ≤ a, D x ∈ Icc 1 β := by
  have key : ∃ p ∈ Icc (0:ℝ) 1, (1-p)*S a + p*W a = 1/β := by
    by_cases h : W a = S a
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have : S a = 1/β := le_antisymm hs (h ▸ hw)
      simp [this]
    · have hpos : 0 < W a - S a := by
        rcases lt_or_eq_of_le (hs.trans hw) with h' | h'
        · linarith
        · exact absurd h'.symm h
      refine ⟨(1/β - S a)/(W a - S a), ⟨div_nonneg (by linarith) hpos.le,
        (div_le_one hpos).2 (by linarith)⟩, ?_⟩
      field_simp
      ring
  obtain ⟨p, ⟨hp0, hp1⟩, hp⟩ := key
  refine ⟨p, ⟨hp0, hp1⟩, ?_⟩
  intro D
  have hanti : Antitone D := by
    intro x y hxy
    simp only [D]
    have := hS hxy; have := hW hxy
    apply mul_le_mul_of_nonneg_left _ hβ.le
    nlinarith
  have hDa : D a = 1 := by
    simp only [D]; rw [hp]; field_simp
  refine ⟨hanti, hDa, fun x hx => ⟨hDa ▸ hanti hx, ?_⟩⟩
  simp only [D]
  have h1 := (hrS x).2; have h2 := (hrW x).2
  have : (1-p)*S x + p*W x ≤ 1 := by nlinarith
  nlinarith
