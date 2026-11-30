-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.certify_odd_power_fails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:12:34.732144+00:00
-- url     : https://prove2.me/submissions/c5607535-46d7-46ac-aed1-e406df48ca14

import Mathlib

set_option autoImplicit false

theorem solution (e : ℕ) (he : Odd e) :
    ¬ ∀ (P O : Finset (ℤ × ℤ)) (c : ℤ), O ⊆ P →
      ∑ x ∈ P, (x.1 + x.2 - c) ^ e = ∑ x ∈ O, (x.1 + x.2 - c) ^ e →
      ∀ x ∈ P, x ∉ O → x.1 + x.2 = c := by
  intro h
  have hne : ((0 : ℤ), (-1 : ℤ)) ≠ ((0 : ℤ), (1 : ℤ)) := by simp
  have hsum : ∑ x ∈ ({((0 : ℤ), (-1 : ℤ)), ((0 : ℤ), (1 : ℤ))} : Finset (ℤ × ℤ)),
      (x.1 + x.2 - 0) ^ e = ∑ x ∈ (∅ : Finset (ℤ × ℤ)), (x.1 + x.2 - 0) ^ e := by
    rw [Finset.sum_pair hne, Finset.sum_empty]
    simp [Odd.neg_one_pow he]
  have := h _ ∅ 0 (Finset.empty_subset _) hsum ((0 : ℤ), (-1 : ℤ)) (by simp) (by simp)
  simp at this
