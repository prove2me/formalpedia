-- Prove2me | solution 1 for UnionClosedWojcik.d1_exact_ceiling_regime2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:12:01.91289+00:00
-- url     : https://prove2.me/submissions/964dd59c-b606-4e9d-a6c1-d08962023952

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik in
theorem solution (r s : Nat) (hr : 2 * r ≤ 2 ^ (s + 1) + (s + 1)) :
    subcubeNum2 r s * 2 ^ (s + 1) + 2 * ((s + 2) / 2) * (2 ^ s + 1) ≤
      (2 * r + (s + 1) * 2 ^ (s + 1)) * (2 ^ s + 1) := by
  unfold subcubeNum2
  have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; omega
  have hPpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  rw [hpow] at hr ⊢
  generalize 2 ^ s = P at hPpos hr ⊢
  have hL1 : (2 * r + s * P) * (2 * P) = 4 * r * P + 2 * s * P * P := by
    rw [Nat.add_mul]
    have e1 : 2 * r * (2 * P) = 4 * r * P := by
      calc 2 * r * (2 * P) = 2 * (r * (2 * P)) := Nat.mul_assoc 2 r (2 * P)
        _ = 2 * (2 * (r * P)) := by rw [Nat.mul_left_comm r 2 P]
        _ = 4 * (r * P) := by rw [← Nat.mul_assoc]
        _ = 4 * r * P := (Nat.mul_assoc 4 r P).symm
    have e2 : s * P * (2 * P) = 2 * s * P * P := by
      calc s * P * (2 * P) = s * (P * (2 * P)) := Nat.mul_assoc s P (2 * P)
        _ = s * (2 * (P * P)) := by rw [Nat.mul_left_comm P 2 P]
        _ = 2 * (s * (P * P)) := Nat.mul_left_comm s 2 (P * P)
        _ = 2 * (s * P * P) := by rw [Nat.mul_assoc s P P]
        _ = 2 * s * P * P := by rw [← Nat.mul_assoc 2 (s * P) P, ← Nat.mul_assoc 2 s P]
    omega
  have hR1 : (2 * r + (s + 1) * (2 * P)) * (P + 1) =
      2 * r * P + 2 * r + 2 * s * P * P + 2 * P * P + 2 * s * P + 2 * P := by
    have e0 : (s + 1) * (2 * P) = 2 * s * P + 2 * P := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm s 2]
    rw [e0, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
        Nat.mul_add, Nat.mul_one]
    omega
  rw [hL1, hR1]
  have htight : 2 * r * (P - 1) ≤ (2 * P + (s + 1)) * (P - 1) := Nat.mul_le_mul_right (P - 1) hr
  have hP1 : (P - 1) + 1 = P := by omega
  have hmul_sub1 : 2 * r * (P - 1) + 2 * r = 2 * r * P := by
    calc 2 * r * (P - 1) + 2 * r = 2 * r * ((P - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 * r * P := by rw [hP1]
  have hmul_sub2 : (2 * P + (s + 1)) * (P - 1) + (2 * P + (s + 1)) = 2 * P * P + s * P + P := by
    calc (2 * P + (s + 1)) * (P - 1) + (2 * P + (s + 1))
        = (2 * P + (s + 1)) * ((P - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = (2 * P + (s + 1)) * P := by rw [hP1]
      _ = 2 * P * P + s * P + P := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have hfl : 2 * ((s + 2) / 2) ≤ s + 2 := by omega
  have hflP : 2 * ((s + 2) / 2) * (P + 1) ≤ (s + 2) * (P + 1) := Nat.mul_le_mul_right (P + 1) hfl
  have hexp : (s + 2) * (P + 1) = s * P + 2 * P + s + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]; omega
  have h4r : 4 * r * P = 2 * r * P + 2 * r * P := by
    have : 4 * r = 2 * r + 2 * r := by omega
    rw [this, Nat.add_mul]
  have h2sP : 2 * s * P = s * P + s * P := by
    have : 2 * s = s + s := by omega
    rw [this, Nat.add_mul]
  omega
