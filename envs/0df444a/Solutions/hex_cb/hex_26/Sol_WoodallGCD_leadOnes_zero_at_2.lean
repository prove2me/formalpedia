-- Prove2me | solution 2 for WoodallGCD.leadOnes_zero_at
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:55:29.812205+00:00
-- url     : https://prove2.me/submissions/aa46c5c8-848a-4817-b3b3-cfa90514d3cf

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_09.hex_c6.Thm_WoodallGCD_ite_eq_left_dec
import Theorems.hex_6a.hex_8b.Thm_WoodallGCD_ite_eq_right_dec
import Theorems.hex_14.hex_2d.Thm_WoodallGCD_leadOnes_le

open WoodallGCD

theorem solution (n : Nat) (y : Nat → Nat) (hy : ∀ c, c < n → y c = 0 ∨ y c = 1) :
    leadOnes n y < n → y (leadOnes n y) = 0 := by
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro hlt
    unfold leadOnes at hlt ⊢
    cases (inferInstance : Decidable (leadOnes k y = k ∧ y k = 1)) with
    | isTrue h =>
      rw [ite_eq_left_dec h] at hlt
      omega
    | isFalse h =>
      rw [ite_eq_right_dec h] at hlt ⊢
      have hle := leadOnes_le k y
      by_cases heq : leadOnes k y = k
      · rw [heq]
        have h01 := hy k (by omega)
        rcases h01 with h0 | h1
        · exact h0
        · exact absurd ⟨heq, h1⟩ h
      · exact ih (fun c hc => hy c (by omega)) (by omega)
