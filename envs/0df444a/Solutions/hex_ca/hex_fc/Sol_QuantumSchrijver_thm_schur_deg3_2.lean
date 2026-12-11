-- Prove2me | solution 2 for QuantumSchrijver.thm_schur_deg3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:48:17.113472+00:00
-- url     : https://prove2.me/submissions/eac5828a-66df-4c4c-9ebf-f31de36c2724

import Theorems.hex_c1.hex_cb.Thm_QuantumSchrijver_cub_sum_id

open QuantumSchrijver

theorem solution (a b c S : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = S) :
    4 * (S * (a * b + b * c + c * a)) - S * (S * S) ≤ 9 * (a * (b * c)) := by
  have hschur_id : a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) =
      S * (S * S) - 4 * (S * (a * b + b * c + c * a)) + 9 * (a * (b * c)) := by
    have hci := cub_sum_id a b c
    rw [hsum, Int.mul_assoc S S S, Int.mul_assoc 3 S _] at hci
    have hlhs : a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) =
        a * (a * a) + b * (b * b) + c * (c * c) + 3 * (a * (b * c)) -
        (a + b + c) * (a * b + b * c + c * a) + 3 * (a * (b * c)) := by
      have c1 : b * a = a * b := Int.mul_comm b a
      have c2 : c * a = a * c := Int.mul_comm c a
      have c3 : c * b = b * c := Int.mul_comm c b
      have h2 : b * (a * b) = a * (b * b) := by rw [Int.mul_comm b (a * b), Int.mul_assoc]
      have h3 : b * (a * c) = a * (b * c) := by rw [Int.mul_comm b (a * c), Int.mul_assoc, c3]
      have h5 : c * (a * b) = a * (b * c) := by rw [Int.mul_comm c (a * b), Int.mul_assoc]
      have h6 : c * (a * c) = a * (c * c) := by rw [Int.mul_comm c (a * c), Int.mul_assoc]
      have h8 : c * (b * c) = b * (c * c) := by rw [Int.mul_comm c (b * c), Int.mul_assoc]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc,
                 c1, c2, c3, h2, h3, h5, h6, h8]
      omega
    rw [hsum] at hlhs
    omega
  have hord : ∀ x y z : Int, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
    intro x y z hz hyz hxy
    have ht1 : x * (x - y) * (x - z) + y * (y - x) * (y - z) =
        (x - y) * (x * (x - z) - y * (y - z)) := by
      have h1 : y * (y - x) * (y - z) = -((x - y) * (y * (y - z))) := by
        have hsub : y - x = -(x - y) := by omega
        rw [hsub, Int.mul_neg, Int.mul_comm y (x - y), Int.neg_mul, Int.mul_assoc]
      have h2 : x * (x - y) * (x - z) = (x - y) * (x * (x - z)) := by
        rw [Int.mul_comm x (x - y), Int.mul_assoc]
      rw [h1, h2, Int.mul_sub (x - y) (x * (x - z)) (y * (y - z))]; omega
    have ht2 : z * (z - x) * (z - y) = z * ((x - z) * (y - z)) := by
      have h1 : (z - x) * (z - y) = (x - z) * (y - z) := by
        have hx : z - x = -(x - z) := by omega
        have hy : z - y = -(y - z) := by omega
        rw [hx, hy, Int.neg_mul_neg]
      rw [Int.mul_assoc, h1]
    have hge1 : 0 ≤ x * (x - z) - y * (y - z) := by
      have h1 : y * (y - z) ≤ x * (y - z) := Int.mul_le_mul_of_nonneg_right hxy (by omega)
      have h2 : x * (y - z) ≤ x * (x - z) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have hp1 : 0 ≤ (x - y) * (x * (x - z) - y * (y - z)) := Int.mul_nonneg (by omega) hge1
    have hp2 : 0 ≤ z * ((x - z) * (y - z)) := Int.mul_nonneg hz (Int.mul_nonneg (by omega) (by omega))
    rw [ht1, ht2]; omega
  have hnonneg : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
    if hab : b ≤ a then
      if hbc : c ≤ b then
        exact hord a b c hc hbc hab
      else if hac : c ≤ a then
        have h := hord a c b hb (by omega) hac
        have e1 : a * (a - c) * (a - b) = a * (a - b) * (a - c) := by rw [Int.mul_assoc, Int.mul_comm (a - c) (a - b), ← Int.mul_assoc]
        have e2 : b * (b - a) * (b - c) = b * (b - c) * (b - a) := by rw [Int.mul_assoc, Int.mul_comm (b - a) (b - c), ← Int.mul_assoc]
        have e3 : c * (c - a) * (c - b) = c * (c - b) * (c - a) := by rw [Int.mul_assoc, Int.mul_comm (c - a) (c - b), ← Int.mul_assoc]
        omega
      else
        have h := hord c a b hb hab (by omega)
        have e1 : a * (a - c) * (a - b) = a * (a - b) * (a - c) := by rw [Int.mul_assoc, Int.mul_comm (a - c) (a - b), ← Int.mul_assoc]
        have e2 : b * (b - c) * (b - a) = b * (b - a) * (b - c) := by rw [Int.mul_assoc, Int.mul_comm (b - c) (b - a), ← Int.mul_assoc]
        omega
    else if hac : c ≤ a then
      have h := hord b a c hc hac (by omega)
      have e2 : c * (c - b) * (c - a) = c * (c - a) * (c - b) := by rw [Int.mul_assoc, Int.mul_comm (c - b) (c - a), ← Int.mul_assoc]
      omega
    else if hbc : c ≤ b then
      have h := hord b c a ha (by omega) hbc
      have e1 : b * (b - c) * (b - a) = b * (b - a) * (b - c) := by rw [Int.mul_assoc, Int.mul_comm (b - c) (b - a), ← Int.mul_assoc]
      have e2 : c * (c - b) * (c - a) = c * (c - a) * (c - b) := by rw [Int.mul_assoc, Int.mul_comm (c - b) (c - a), ← Int.mul_assoc]
      have e3 : a * (a - c) * (a - b) = a * (a - b) * (a - c) := by rw [Int.mul_assoc, Int.mul_comm (a - c) (a - b), ← Int.mul_assoc]
      omega
    else
      have h := hord c b a ha (by omega) (by omega)
      have e1 : c * (c - b) * (c - a) = c * (c - a) * (c - b) := by rw [Int.mul_assoc, Int.mul_comm (c - b) (c - a), ← Int.mul_assoc]
      have e2 : b * (b - c) * (b - a) = b * (b - a) * (b - c) := by rw [Int.mul_assoc, Int.mul_comm (b - c) (b - a), ← Int.mul_assoc]
      have e3 : a * (a - c) * (a - b) = a * (a - b) * (a - c) := by rw [Int.mul_assoc, Int.mul_comm (a - c) (a - b), ← Int.mul_assoc]
      omega
  omega
