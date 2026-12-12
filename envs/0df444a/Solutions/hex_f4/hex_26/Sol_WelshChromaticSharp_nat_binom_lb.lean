-- Prove2me | solution 1 for WelshChromaticSharp.nat_binom_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:07:10.495921+00:00
-- url     : https://prove2.me/submissions/3ec5379f-4d99-4a0b-abd4-ade262209451

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution (T d : Nat) (m : Nat) :
    T ^ m + m * d * T ^ (m - 1) ≤ (T + d) ^ m := by
  cases m with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      exact Nat.le_refl _
    | succ k ih =>
      have hstep : (T + d) ^ (k + 2) = (T + d) ^ (k + 1) * (T + d) := Nat.pow_succ _ _
      rw [hstep]
      have h1 : (T ^ (k + 1) + (k + 1) * d * T ^ k) * (T + d) ≤ (T + d) ^ (k + 1) * (T + d) :=
        Nat.mul_le_mul_right _ ih
      have h2 : T ^ (k + 2) + (k + 2) * d * T ^ (k + 1) ≤
          (T ^ (k + 1) + (k + 1) * d * T ^ k) * (T + d) := by
        have hp : T ^ (k + 2) = T ^ (k + 1) * T := Nat.pow_succ T (k + 1)
        have hp2 : T ^ (k + 1) = T ^ k * T := Nat.pow_succ T k
        have hterm : (k + 1) * d * T ^ k * T = (k + 1) * d * T ^ (k + 1) := by
          rw [hp2]; ac_rfl
        have hterm2 : T ^ (k + 1) * d = d * T ^ (k + 1) := Nat.mul_comm _ _
        have hexp : (T ^ (k + 1) + (k + 1) * d * T ^ k) * (T + d) =
            T ^ (k + 1) * T + d * T ^ (k + 1) + (k + 1) * d * T ^ (k + 1) +
            (k + 1) * d * T ^ k * d := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, hterm, hterm2]; omega
        have hcomb : (k + 2) * d * T ^ (k + 1) = d * T ^ (k + 1) + (k + 1) * d * T ^ (k + 1) := by
          have hk : k + 2 = 1 + (k + 1) := by omega
          rw [hk, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        rw [hp, hexp, hcomb]; omega
      exact Nat.le_trans h2 h1
