-- Prove2me | solution 1 for MacWilliamsChi2Coding.choose_step_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:37:26.888752+00:00
-- url     : https://prove2.me/submissions/4428879e-e8e6-4320-a1ba-1dd7072035e0

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_3a.hex_c2.Thm_MacWilliamsChi2Coding_choose_one_right
import Theorems.hex_d8.hex_a5.Thm_MacWilliamsChi2Coding_choose_succ_mul
import Theorems.hex_63.hex_ff.Thm_MacWilliamsChi2Coding_choose_zero_right

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (a b : Nat) (hb : b ≤ a) :
    (b + 1) * choose a (b + 1) = (a - b) * choose a b := by
  induction a generalizing b with
  | zero =>
    have : b = 0 := by omega
    subst this; rfl
  | succ a' iha =>
    cases b with
    | zero =>
      simp [choose, choose_zero_right, choose_one_right]
      omega
    | succ b' =>
      have hleft := choose_succ_mul a' (b' + 1)
      have hmid := choose_succ_mul a' b'
      have hind := iha b' (by omega)
      have h1 : (b' + 1) * ((b' + 2) * choose (a' + 1) (b' + 2)) =
          (b' + 1) * ((a' - b') * choose (a' + 1) (b' + 1)) := by
        rw [hleft]
        have ha : (b' + 1) * ((a' + 1) * choose a' (b' + 1)) =
            (a' + 1) * ((b' + 1) * choose a' (b' + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (b' + 1) (a' + 1), Nat.mul_assoc]
        have hb' : (b' + 1) * ((a' - b') * choose (a' + 1) (b' + 1)) =
            (a' - b') * ((b' + 1) * choose (a' + 1) (b' + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (b' + 1) (a' - b'), Nat.mul_assoc]
        rw [ha, hb', hind, hmid]
        rw [← Nat.mul_assoc, Nat.mul_comm (a' + 1) (a' - b'), Nat.mul_assoc]
      have hcancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b' + 1) h1
      simpa [Nat.succ_sub_succ] using hcancel
