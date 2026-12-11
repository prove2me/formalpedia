-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_ten_dge3_u_gt_w
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:22:48.41689+00:00
-- url     : https://prove2.me/submissions/210ea9e2-cde4-4096-9aef-b10f4a33606a

import Theorems.hex_db.hex_dc.Thm_HypercubeStarConesSNF_pow2_ge_2d_plus_2

open HypercubeStarConesSNF

theorem solution (d m : Nat) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    d * d * m - 4 < 2 ^ d * ((d - 1) * m - 1) := by
  have hpow : 2 * d + 2 ≤ 2 ^ d := pow2_ge_2d_plus_2 d hd
  have h1 : (2 * d + 2) * ((d - 1) * m - 1) ≤ 2 ^ d * ((d - 1) * m - 1) :=
    Nat.mul_le_mul_right ((d - 1) * m - 1) hpow
  -- Write d = k + 3, m = r + 2 cleanly with zero Nat subtraction!
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub : 3 + k - 1 = k + 2 := by omega
  have hm1 : (k + 2) * (2 + r) - 1 = (k + 2) * r + 2 * k + 3 := by
    rw [Nat.mul_add (k + 2) 2 r]; omega
  rw [hsub, hm1] at h1 ⊢
  -- LHS <= d*d*m = (k+3)*(k+3)*(r+2) < (2*(k+3)+2)*((k+2)*r + 2*k + 3) + 4!
  have hsq : (3 + k) * (3 + k) = k * k + 6 * k + 9 := by
    rw [Nat.add_mul 3 k (3 + k), Nat.mul_add 3 3 k, Nat.mul_add k 3 k]; omega
  have hL : (3 + k) * (3 + k) * (2 + r) = (k * k + 6 * k + 9) * r + 2 * (k * k + 6 * k + 9) := by
    rw [hsq, Nat.mul_add (k * k + 6 * k + 9) 2 r, Nat.mul_comm (k * k + 6 * k + 9) 2]; omega
  have hR : (2 * (3 + k) + 2) * ((k + 2) * r + 2 * k + 3) =
      (2 * (k * k) + 12 * k + 16) * r + (4 * (k * k) + 22 * k + 24) := by
    have h8 : 2 * (3 + k) + 2 = 2 * k + 8 := by omega
    have hassoc : (k + 2) * r + 2 * k + 3 = (k + 2) * r + (2 * k + 3) := by omega
    rw [h8, hassoc, Nat.mul_add (2 * k + 8) ((k + 2) * r) (2 * k + 3)]
    have hkr : (2 * k + 8) * ((k + 2) * r) = ((2 * k + 8) * (k + 2)) * r := (Nat.mul_assoc _ _ _).symm
    have hkk1 : (2 * k + 8) * (k + 2) = 2 * (k * k) + 12 * k + 16 := by
      rw [Nat.add_mul (2 * k) 8 (k + 2), Nat.mul_add (2 * k) k 2, Nat.mul_add 8 k 2]
      have : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
      omega
    have hkk2 : (2 * k + 8) * (2 * k + 3) = 4 * (k * k) + 22 * k + 24 := by
      rw [Nat.add_mul (2 * k) 8 (2 * k + 3), Nat.mul_add (2 * k) (2 * k) 3, Nat.mul_add 8 (2 * k) 3]
      have : 2 * k * (2 * k) = 4 * (k * k) := by
        rw [Nat.mul_assoc 2 k (2 * k), Nat.mul_left_comm k 2 k, ← Nat.mul_assoc 2 2 (k * k)]
      omega
    rw [hkr, hkk1, hkk2]
  have hr_le : (k * k + 6 * k + 9) * r ≤ (2 * (k * k) + 12 * k + 16) * r :=
    Nat.mul_le_mul_right r (by omega)
  omega
