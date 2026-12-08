-- Prove2me | solution 1 for VpVnpSeparationCore.clifford_linear_comb_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:35:30.041558+00:00
-- url     : https://prove2.me/submissions/b83efa6e-03b2-4787-bb0b-dda46afb644a

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem solution (a b : Int) :
    let L := mat2Add (mat2Scale a pauliX) (mat2Scale b pauliZ)
    mat2Mul L L = mat2Scale (a * a + b * b) I2 := by
  dsimp only [mat2Mul, mat2Add, mat2Scale, pauliX, pauliZ, I2]
  have h11 : (a * 0 + b * 1) * (a * 0 + b * 1) + (a * 1 + b * 0) * (a * 1 + b * 0) =
      (a * a + b * b) * 1 := by simp only [Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one]; omega
  have h12 : (a * 0 + b * 1) * (a * 1 + b * 0) + (a * 1 + b * 0) * (a * 0 + b * -1) =
      (a * a + b * b) * 0 := by
    simp only [Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one]
    have hm : a * (b * -1) = -(b * a) := by
      have : b * -1 = -b := by omega
      rw [this, Int.mul_neg, Int.mul_comm a b]
    rw [hm]; omega
  have h21 : (a * 1 + b * 0) * (a * 0 + b * 1) + (a * 0 + b * -1) * (a * 1 + b * 0) =
      (a * a + b * b) * 0 := by
    simp only [Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one]
    have hm : b * -1 * a = -(a * b) := by
      have : b * -1 = -b := by omega
      rw [this, Int.neg_mul, Int.mul_comm b a]
    rw [hm]; omega
  have h22 : (a * 1 + b * 0) * (a * 1 + b * 0) + (a * 0 + b * -1) * (a * 0 + b * -1) =
      (a * a + b * b) * 1 := by
    simp only [Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one]
    have hm : b * -1 * (b * -1) = b * b := by
      have : b * -1 = -b := by omega
      rw [this, Int.neg_mul_neg]
    rw [hm]
  rw [h11, h12, h21, h22]
