-- Prove2me | solution 1 for MindUpload.FoldedAliasing.sharpTwoClockAliasThreshold
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:06:59.532663+00:00
-- url     : https://prove2.me/submissions/754dbe17-0182-4a8e-aba9-5b5760bcd2d6

import Mathlib.Data.Nat.GCD.Basic

theorem solution
    (m n : ℕ) (hm : 3 ≤ m) (hmn : m < n)
    (cop : Nat.Coprime m n) (oddm : m % 2 = 1) (oddn : n % 2 = 1) :
    let sameFolded := fun f g : ℕ =>
      (m ∣ f - g ∨ m ∣ f + g) ∧ (n ∣ f - g ∨ n ∣ f + g)
    (∀ f g : ℕ, g < f → sameFolded f g → m+n ≤ 2*f) ∧
    ((n-m)/2 < (m+n)/2 ∧ sameFolded ((m+n)/2) ((n-m)/2)) := by
  intro sameFolded
  refine ⟨?_, ?_, ?_⟩
  · intro f g hgf h
    obtain ⟨h1, h2⟩ := h
    have p1 : 0 < f - g := by omega
    have p2 : 0 < f + g := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have := Nat.le_of_dvd p1 h1; have := Nat.le_of_dvd p1 h2; omega
    · have := Nat.le_of_dvd p1 h1; have := Nat.le_of_dvd p2 h2; omega
    · have := Nat.le_of_dvd p2 h1; have := Nat.le_of_dvd p1 h2; omega
    · have hmn' := Nat.le_of_dvd p2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd cop h1 h2)
      have h3 : 3 * n ≤ m * n := Nat.mul_le_mul_right n hm
      omega
  · omega
  · have e1 : (m + n) / 2 - (n - m) / 2 = m := by omega
    have e2 : (m + n) / 2 + (n - m) / 2 = n := by omega
    show (m ∣ (m + n) / 2 - (n - m) / 2 ∨ m ∣ (m + n) / 2 + (n - m) / 2) ∧
      (n ∣ (m + n) / 2 - (n - m) / 2 ∨ n ∣ (m + n) / 2 + (n - m) / 2)
    rw [e1, e2]
    exact ⟨Or.inl (Nat.dvd_refl m), Or.inr (Nat.dvd_refl n)⟩
