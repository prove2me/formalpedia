-- Prove2me | solution 1 for QuantumSchrijver.thm_cubic_sum_le_9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:44:16.660403+00:00
-- url     : https://prove2.me/submissions/037c6d39-8aad-44cc-951b-ed608d23ddb1

import Theorems.hex_c1.hex_cb.Thm_QuantumSchrijver_cub_sum_id

open QuantumSchrijver

theorem solution (a b c S : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha2 : a ≤ 2 * S) (hb2 : b ≤ 2 * S) (hc2 : c ≤ 2 * S)
    (hsum : a + b + c = 3 * S) :
    a * (a * a) + b * (b * b) + c * (c * c) ≤ 9 * (S * (S * S)) := by
  have he2 : 2 * (S * S) ≤ a * b + b * c + c * a := by
    if haS : S ≤ a then
      have h1 : 0 ≤ (2 * S - a) * (a - S) := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ b * c := Int.mul_nonneg hb0 hc0
      have hbc : b + c = 3 * S - a := by omega
      have h3 : a * b + c * a = a * (3 * S - a) := by
        rw [Int.mul_comm c a, ← Int.mul_add, hbc]
      have haS_c : a * S = S * a := Int.mul_comm a S
      have h4 : a * (3 * S - a) = 3 * (S * a) - a * a := by
        rw [Int.mul_sub, Int.mul_comm a (3 * S), Int.mul_assoc]
      have h5 : (2 * S - a) * (a - S) = 2 * (S * a) - 2 * (S * S) - a * a + S * a := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, haS_c]; omega
      omega
    else if hbS : S ≤ b then
      have h1 : 0 ≤ (2 * S - b) * (b - S) := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ a * c := Int.mul_nonneg ha0 hc0
      have hac : a + c = 3 * S - b := by omega
      have h3 : a * b + b * c = b * (3 * S - b) := by
        rw [Int.mul_comm a b, ← Int.mul_add, hac]
      have hbS_c : b * S = S * b := Int.mul_comm b S
      have hca_c : c * a = a * c := Int.mul_comm c a
      have h4 : b * (3 * S - b) = 3 * (S * b) - b * b := by
        rw [Int.mul_sub, Int.mul_comm b (3 * S), Int.mul_assoc]
      have h5 : (2 * S - b) * (b - S) = 2 * (S * b) - 2 * (S * S) - b * b + S * b := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, hbS_c]; omega
      omega
    else
      have hcS : S ≤ c := by omega
      have h1 : 0 ≤ (2 * S - c) * (c - S) := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
      have hab : a + b = 3 * S - c := by omega
      have h3 : b * c + c * a = c * (3 * S - c) := by
        rw [Int.mul_comm b c, Int.add_comm, ← Int.mul_add, hab]
      have hcS_c : c * S = S * c := Int.mul_comm c S
      have h4 : c * (3 * S - c) = 3 * (S * c) - c * c := by
        rw [Int.mul_sub, Int.mul_comm c (3 * S), Int.mul_assoc]
      have h5 : (2 * S - c) * (c - S) = 2 * (S * c) - 2 * (S * S) - c * c + S * c := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, hcS_c]; omega
      omega
  have hprod : 0 ≤ (2 * S - a) * (2 * S - b) * (2 * S - c) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hterm2 : 0 ≤ 3 * S * (a * b + b * c + c * a - 2 * (S * S)) :=
    Int.mul_nonneg (by omega) (Int.sub_nonneg.mpr he2)
  have h1 : a * (a * a) + b * (b * b) + c * (c * c) =
      27 * (S * (S * S)) - 9 * (S * (a * b + b * c + c * a)) + 3 * (a * (b * c)) := by
    have hci := cub_sum_id a b c
    rw [hsum] at hci
    have h27 : (3 * S) * (3 * S) * (3 * S) = 27 * (S * (S * S)) := by
      have p1 : (3 * S) * (3 * S) = 9 * (S * S) := by
        rw [Int.mul_assoc 3 S (3 * S), Int.mul_left_comm S 3 S, ← Int.mul_assoc 3 3 (S * S)]
        omega
      rw [p1, Int.mul_assoc 9 (S * S) (3 * S), Int.mul_left_comm (S * S) 3 S,
          ← Int.mul_assoc 9 3 _, Int.mul_comm (S * S) S]
      omega
    have h9 : 3 * (3 * S) * (a * b + b * c + c * a) = 9 * (S * (a * b + b * c + c * a)) := by
      rw [← Int.mul_assoc 3 3 S, Int.mul_assoc (3 * 3) S _]; omega
    omega
  have h2 : (2 * S - a) * (2 * S - b) * (2 * S - c) =
      -(4 * (S * (S * S))) + 2 * (S * (a * b + b * c + c * a)) - a * (b * c) := by
    have hexp2 : (2 * S - a) * (2 * S - b) * (2 * S - c) =
        8 * (S * (S * S)) - 4 * ((S * S) * (a + b + c)) +
        2 * (S * (a * b + b * c + c * a)) - a * (b * c) := by
      have c4 : a * (2 * S) = 2 * (S * a) := by rw [Int.mul_left_comm a 2 S, Int.mul_comm a S]
      have c5 : b * (2 * S) = 2 * (S * b) := by rw [Int.mul_left_comm b 2 S, Int.mul_comm b S]
      have c7 : S * (2 * S) = 2 * (S * S) := Int.mul_left_comm S 2 S
      have c8 : S * (2 * (S * a)) = 2 * (S * (S * a)) := Int.mul_left_comm S 2 (S * a)
      have c9 : S * (2 * (S * b)) = 2 * (S * (S * b)) := Int.mul_left_comm S 2 (S * b)
      have c11 : S * (2 * (S * S)) = 2 * (S * (S * S)) := Int.mul_left_comm S 2 (S * S)
      have c14 : a * (2 * (S * b)) = 2 * (S * (a * b)) := by
        rw [Int.mul_left_comm a 2 (S * b), Int.mul_left_comm a S b]
      have c15 : S * (c * a) = S * (a * c) := by rw [Int.mul_comm c a]
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc,
                 c4, c5, c7, c8, c9, c11, c14, c15]
      omega
    rw [hsum] at hexp2
    have h12 : 4 * ((S * S) * (3 * S)) = 12 * (S * (S * S)) := by
      rw [Int.mul_left_comm (S * S) 3 S, ← Int.mul_assoc 4 3 _, Int.mul_comm (S * S) S]
      omega
    omega
  have h3 : 3 * S * (a * b + b * c + c * a - 2 * (S * S)) =
      3 * (S * (a * b + b * c + c * a)) - 6 * (S * (S * S)) := by
    rw [Int.mul_sub, Int.mul_assoc 3 S _, Int.mul_assoc 3 S _,
        Int.mul_left_comm S 2 (S * S), ← Int.mul_assoc 3 2 _]
    omega
  omega
