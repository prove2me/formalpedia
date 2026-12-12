-- Prove2me | solution 2 for WoodallGCD.leadOnes_ones_below
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:55:13.317298+00:00
-- url     : https://prove2.me/submissions/cf93b3bb-8777-4b3a-8834-09842262e7af

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_09.hex_c6.Thm_WoodallGCD_ite_eq_left_dec
import Theorems.hex_6a.hex_8b.Thm_WoodallGCD_ite_eq_right_dec

open WoodallGCD

theorem solution (n : Nat) (y : Nat → Nat) :
    ∀ c, c < leadOnes n y → y c = 1 := by
  induction n with
  | zero => intro c hc; unfold leadOnes at hc; omega
  | succ k ih =>
    intro c hc
    unfold leadOnes at hc
    cases (inferInstance : Decidable (leadOnes k y = k ∧ y k = 1)) with
    | isTrue h =>
      rw [ite_eq_left_dec h] at hc
      by_cases hck : c = k
      · subst hck; exact h.2
      · exact ih c (by omega)
    | isFalse h =>
      rw [ite_eq_right_dec h] at hc
      exact ih c hc
