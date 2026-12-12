-- Prove2me | solution 1 for WoodallGCD.leadOnes_ones_below
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:49:28.646388+00:00
-- url     : https://prove2.me/submissions/cc6fda4e-0bac-489e-b8bd-41a7a6e0300e

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem below_aux (n : Nat) (y : Nat → Nat) : ∀ c, c < leadOnes n y → y c = 1 := by
  induction n with
  | zero => simp [leadOnes]
  | succ k ih =>
    intro c hc
    simp only [leadOnes] at hc
    by_cases h : leadOnes k y = k ∧ y k = 1
    · rw [if_pos h] at hc
      by_cases hck : c = k
      · subst hck; exact h.2
      · exact ih c (by omega)
    · rw [if_neg h] at hc
      exact ih c hc

theorem solution (n : Nat) (y : Nat → Nat) :
    ∀ c, c < leadOnes n y → y c = 1 := below_aux n y
