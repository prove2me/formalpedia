-- Prove2me | solution 1 for LogRankBarrierSharp.gcd_eq_one_of_odd_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:53:34.593771+00:00
-- url     : https://prove2.me/submissions/2218d4ab-d009-44ab-8c55-c0a29019ce0b

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (a n c : Nat)
    (hodd : a % 2 = 1)
    (hrel : n = 2 * a + c ∨ 2 * a = n + c)
    (hc : c = 2 ∨ c = 4) : Nat.gcd a n = 1 := by
  have hdvd_a : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
  have hdvd_n : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
  have hdvd_2a : Nat.gcd a n ∣ 2 * a := Nat.dvd_trans hdvd_a (Nat.dvd_mul_left a 2)
  have hdvd_c : Nat.gcd a n ∣ c := by
    rcases hrel with h | h
    · have : c = n - 2 * a := by omega
      rw [this]; exact Nat.dvd_sub hdvd_n hdvd_2a
    · have : c = 2 * a - n := by omega
      rw [this]; exact Nat.dvd_sub hdvd_2a hdvd_n
  have hdvd_4 : Nat.gcd a n ∣ 4 := by
    rcases hc with rfl | rfl
    · exact Nat.dvd_trans hdvd_c (by decide)
    · exact hdvd_c
  have hle4 : Nat.gcd a n ≤ 4 := Nat.le_of_dvd (by omega) hdvd_4
  have hpos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_left n (by omega)
  have hcases : Nat.gcd a n = 1 ∨ Nat.gcd a n = 2 ∨ Nat.gcd a n = 3 ∨ Nat.gcd a n = 4 := by omega
  rcases hcases with h | h | h | h
  · exact h
  · rw [h] at hdvd_a; rcases hdvd_a with ⟨k, hk⟩; omega
  · rw [h] at hdvd_4; rcases hdvd_4 with ⟨k, hk⟩; omega
  · rw [h] at hdvd_a; rcases hdvd_a with ⟨k, hk⟩; omega
