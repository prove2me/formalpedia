-- Prove2me | solution 1 for WoodallGCD.leadOnes_zero_at
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:49:29.585145+00:00
-- url     : https://prove2.me/submissions/5bcc688a-eebe-4fa7-ad85-292304c653ca

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem le_aux (n : Nat) (y : Nat → Nat) : leadOnes n y ≤ n := by
  induction n with
  | zero => simp [leadOnes]
  | succ k ih =>
    simp only [leadOnes]
    by_cases h : leadOnes k y = k ∧ y k = 1
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

theorem zero_aux (n : Nat) (y : Nat → Nat) (hy : ∀ c, c < n → y c = 0 ∨ y c = 1) :
    leadOnes n y < n → y (leadOnes n y) = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    intro hlt
    have hk := ih (fun c hc => hy c (by omega))
    simp only [leadOnes] at hlt ⊢
    by_cases h : leadOnes k y = k ∧ y k = 1
    · rw [if_pos h] at hlt; omega
    · rw [if_neg h] at hlt ⊢
      by_cases h1 : leadOnes k y < k
      · exact hk h1
      · have : leadOnes k y = k := by have := le_aux k y; omega
        have h2 : y k ≠ 1 := fun h' => h ⟨this, h'⟩
        rw [this]
        rcases hy k (by omega) with h3 | h3
        · exact h3
        · exact absurd h3 h2

theorem solution (n : Nat) (y : Nat → Nat) (hy : ∀ c, c < n → y c = 0 ∨ y c = 1) :
    leadOnes n y < n → y (leadOnes n y) = 0 := zero_aux n y hy
