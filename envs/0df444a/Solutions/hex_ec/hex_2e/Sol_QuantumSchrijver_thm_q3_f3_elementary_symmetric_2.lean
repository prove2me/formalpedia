-- Prove2me | solution 2 for QuantumSchrijver.thm_q3_f3_elementary_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:48:05.7363+00:00
-- url     : https://prove2.me/submissions/23576b0b-1b0b-4658-a600-8f8e5bed9342

import Theorems.hex_c1.hex_cb.Thm_QuantumSchrijver_cub_sum_id

open QuantumSchrijver

theorem solution (a b c S : Int) (hsum : a + b + c = S) :
    4 * (a * (a * a) + b * (b * b) + c * (c * c)) - 3 * (S * (a * a + b * b + c * c)) + S * (S * S) =
      2 * (S * (S * S) - 3 * (S * (a * b + b * c + c * a)) + 6 * (a * (b * c))) := by
  have hsq : a * a + b * b + c * c = S * S - 2 * (a * b + b * c + c * a) := by
    have h0 : (a + b + c) * (a + b + c) = S * S := by rw [hsum]
    have c1 : b * a = a * b := Int.mul_comm b a
    have c2 : c * a = a * c := Int.mul_comm c a
    have c3 : c * b = b * c := Int.mul_comm c b
    simp only [Int.add_mul, Int.mul_add, c1, c2, c3] at h0
    omega
  have hcub : a * (a * a) + b * (b * b) + c * (c * c) =
      S * (S * S) - 3 * (S * (a * b + b * c + c * a)) + 3 * (a * (b * c)) := by
    have hci := cub_sum_id a b c
    rw [hsum, Int.mul_assoc S S S, Int.mul_assoc 3 S _] at hci
    omega
  have hSsq : S * (a * a + b * b + c * c) = S * (S * S) - 2 * (S * (a * b + b * c + c * a)) := by
    rw [hsq, Int.mul_sub, Int.mul_left_comm S 2 _]
  rw [hSsq, hcub]
  omega
