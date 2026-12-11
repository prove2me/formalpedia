-- Prove2me | solution 1 for YoungMultichainReciprocity.exact_A2_m3_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:50:22.669778+00:00
-- url     : https://prove2.me/submissions/9ac2d743-03ad-44ac-a334-4763276e5c1b

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_78.hex_1f.Thm_YoungMultichainReciprocity_twelveC2m3_exact_sum

open YoungMultichainReciprocity

theorem solution (q : Nat) :
    16 * twelveC2m3 (2 * (q : Int) + 1) q =
      (q : Int) * ((2 * (q : Int) + 1) ^ 4 + 18 * (2 * (q : Int) + 1) ^ 3 +
        128 * (2 * (q : Int) + 1) ^ 2 + 270 * (2 * (q : Int) + 1) + 159) := by
  rw [twelveC2m3_exact_sum]
  unfold m3Poly
  generalize (q : Int) = x
  have p2 : (2 * x + 1) ^ 2 = 4 * (x * x) + 4 * x + 1 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have : 2 * x * (2 * x) = 4 * (x * x) := by
      have : (2 : Int) * 2 = 4 := rfl
      calc 2 * x * (2 * x) = (2 * 2) * (x * x) := by ac_rfl
        _ = 4 * (x * x) := by rw [this]
    rw [this]; omega
  have p3 : (2 * x + 1) ^ 3 = 8 * (x * x * x) + 12 * (x * x) + 6 * x + 1 := by
    rw [Int.pow_succ, p2]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have a1 : 4 * (x * x) * (2 * x) = 8 * (x * x * x) := by
      have : (4 : Int) * 2 = 8 := rfl
      calc 4 * (x * x) * (2 * x) = (4 * 2) * (x * x * x) := by ac_rfl
        _ = 8 * (x * x * x) := by rw [this]
    have a2 : 4 * x * (2 * x) = 8 * (x * x) := by
      have : (4 : Int) * 2 = 8 := rfl
      calc 4 * x * (2 * x) = (4 * 2) * (x * x) := by ac_rfl
        _ = 8 * (x * x) := by rw [this]
    rw [a1, a2]; omega
  have p4 : (2 * x + 1) ^ 4 = 16 * (x * x * x * x) + 32 * (x * x * x) + 24 * (x * x) + 8 * x + 1 := by
    rw [Int.pow_succ, p3]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have a1 : 8 * (x * x * x) * (2 * x) = 16 * (x * x * x * x) := by
      have : (8 : Int) * 2 = 16 := rfl
      calc 8 * (x * x * x) * (2 * x) = (8 * 2) * (x * x * x * x) := by ac_rfl
        _ = 16 * (x * x * x * x) := by rw [this]
    have a2 : 12 * (x * x) * (2 * x) = 24 * (x * x * x) := by
      have : (12 : Int) * 2 = 24 := rfl
      calc 12 * (x * x) * (2 * x) = (12 * 2) * (x * x * x) := by ac_rfl
        _ = 24 * (x * x * x) := by rw [this]
    have a3 : 6 * x * (2 * x) = 12 * (x * x) := by
      have : (6 : Int) * 2 = 12 := rfl
      calc 6 * x * (2 * x) = (6 * 2) * (x * x) := by ac_rfl
        _ = 12 * (x * x) := by rw [this]
    rw [a1, a2, a3]; omega
  have hL1 : (x * x * x + 6 * x * x + 11 * x) * ((2 * x + 1) * (2 * x + 1)) =
      4 * (x * x * x * x * x) + 28 * (x * x * x * x) + 69 * (x * x * x) + 50 * (x * x) + 11 * x := by
    have hsq : (2 * x + 1) * (2 * x + 1) = 4 * (x * x) + 4 * x + 1 := by
      have := p2; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at this; exact this
    rw [hsq]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one]
    have a1 : x * x * x * (4 * (x * x)) = 4 * (x * x * x * x * x) := by ac_rfl
    have a2 : x * x * x * (4 * x) = 4 * (x * x * x * x) := by ac_rfl
    have a3 : 6 * x * x * (4 * (x * x)) = 24 * (x * x * x * x) := by
      have : (6 : Int) * 4 = 24 := rfl
      calc 6 * x * x * (4 * (x * x)) = (6 * 4) * (x * x * x * x) := by ac_rfl
        _ = 24 * (x * x * x * x) := by rw [this]
    have a4 : 6 * x * x * (4 * x) = 24 * (x * x * x) := by
      have : (6 : Int) * 4 = 24 := rfl
      calc 6 * x * x * (4 * x) = (6 * 4) * (x * x * x) := by ac_rfl
        _ = 24 * (x * x * x) := by rw [this]
    have a5 : 6 * x * x = 6 * (x * x) := Int.mul_assoc 6 x x
    have a6 : 11 * x * (4 * (x * x)) = 44 * (x * x * x) := by
      have : (11 : Int) * 4 = 44 := rfl
      calc 11 * x * (4 * (x * x)) = (11 * 4) * (x * x * x) := by ac_rfl
        _ = 44 * (x * x * x) := by rw [this]
    have a7 : 11 * x * (4 * x) = 44 * (x * x) := by
      have : (11 : Int) * 4 = 44 := rfl
      calc 11 * x * (4 * x) = (11 * 4) * (x * x) := by ac_rfl
        _ = 44 * (x * x) := by rw [this]
    rw [a1, a2, a3, a4, a5, a6, a7]; omega
  have hL2 : (2 * x * x * x * x + 9 * x * x * x + 4 * x * x - 21 * x) * (2 * x + 1) =
      4 * (x * x * x * x * x) + 20 * (x * x * x * x) + 17 * (x * x * x) - 38 * (x * x) - 21 * x := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_one]
    have a1 : 2 * x * x * x * x * (2 * x) = 4 * (x * x * x * x * x) := by
      have : (2 : Int) * 2 = 4 := rfl
      calc 2 * x * x * x * x * (2 * x) = (2 * 2) * (x * x * x * x * x) := by ac_rfl
        _ = 4 * (x * x * x * x * x) := by rw [this]
    have a2 : 2 * x * x * x * x = 2 * (x * x * x * x) := by ac_rfl
    have a3 : 9 * x * x * x * (2 * x) = 18 * (x * x * x * x) := by
      have : (9 : Int) * 2 = 18 := rfl
      calc 9 * x * x * x * (2 * x) = (9 * 2) * (x * x * x * x) := by ac_rfl
        _ = 18 * (x * x * x * x) := by rw [this]
    have a4 : 9 * x * x * x = 9 * (x * x * x) := by ac_rfl
    have a5 : 4 * x * x * (2 * x) = 8 * (x * x * x) := by
      have : (4 : Int) * 2 = 8 := rfl
      calc 4 * x * x * (2 * x) = (4 * 2) * (x * x * x) := by ac_rfl
        _ = 8 * (x * x * x) := by rw [this]
    have a6 : 4 * x * x = 4 * (x * x) := Int.mul_assoc 4 x x
    have a7 : 21 * x * (2 * x) = 42 * (x * x) := by
      have : (21 : Int) * 2 = 42 := rfl
      calc 21 * x * (2 * x) = (21 * 2) * (x * x) := by ac_rfl
        _ = 42 * (x * x) := by rw [this]
    rw [a1, a3, a5, a7, a2, a4, a6]; omega
  have hR : x * ((16 * (x * x * x * x) + 32 * (x * x * x) + 24 * (x * x) + 8 * x + 1) +
      18 * (8 * (x * x * x) + 12 * (x * x) + 6 * x + 1) +
      128 * (4 * (x * x) + 4 * x + 1) + 270 * (2 * x + 1) + 159) =
      16 * (x * x * x * x * x) + 176 * (x * x * x * x) + 752 * (x * x * x) + 1168 * (x * x) + 576 * x := by
    have hInner :
        (16 * (x * x * x * x) + 32 * (x * x * x) + 24 * (x * x) + 8 * x + 1) +
        18 * (8 * (x * x * x) + 12 * (x * x) + 6 * x + 1) +
        128 * (4 * (x * x) + 4 * x + 1) + 270 * (2 * x + 1) + 159 =
        16 * (x * x * x * x) + 176 * (x * x * x) + 752 * (x * x) + 1168 * x + 576 := by
      omega
    rw [hInner]
    simp only [Int.mul_add]
    have b1 : x * (16 * (x * x * x * x)) = 16 * (x * x * x * x * x) := by ac_rfl
    have b2 : x * (176 * (x * x * x)) = 176 * (x * x * x * x) := by ac_rfl
    have b3 : x * (752 * (x * x)) = 752 * (x * x * x) := by ac_rfl
    have b4 : x * (1168 * x) = 1168 * (x * x) := by ac_rfl
    have b5 : x * 576 = 576 * x := Int.mul_comm _ _
    rw [b1, b2, b3, b4, b5]
  have c3 : 3 * x * x * x * x = 3 * (x * x * x * x) := by ac_rfl
  have c5 : 5 * x * x * x = 5 * (x * x * x) := by ac_rfl
  have c15 : 15 * x * x = 15 * (x * x) := by ac_rfl
  rw [hL1, hL2, p4, p3, p2, hR, c3, c5, c15]
  omega
