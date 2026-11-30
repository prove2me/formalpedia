-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_nineteen_q4_le_139_ratio_v1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-09-16T20:45:54.035063+00:00
-- url     : https://prove2.me/submissions/76ef8259-b07b-42a1-bb32-a16d28eb6e22

import Mathlib
import Theorems.hex_ae.hex_46.Thm_OddPerfectNumber_geom_sum_last_three_terms_le

theorem solution (q e : Nat) (hqgt : 19 < q) (hqle : q ≤ 139) (he : 1 ≤ e) :
    19461 * q ^ (2*e) ≤ 19321 * (∑ i ∈ Finset.range (2*e + 1), q ^ i) := by
  have hn : 2 ≤ 2*e := by omega
  have hlast := OddPerfectNumber.geom_sum_last_three_terms_le q (2*e) hn
  have hpow1 : q ^ (2*e) = q^2 * q^(2*e-2) := by
    calc
      q ^ (2*e) = q ^ ((2*e-2) + 2) := by congr 1 <;> omega
      _ = q^2 * q^(2*e-2) := by rw [pow_add]; ring
  have hpow2 : q ^ (2*e-1) = q * q^(2*e-2) := by
    calc
      q ^ (2*e-1) = q ^ ((2*e-2) + 1) := by congr 1 <;> omega
      _ = q * q^(2*e-2) := by rw [pow_add]; ring
  have hq2 : q*q ≤ q*139 := Nat.mul_le_mul_left q hqle
  have hq2scaled : 140*(q*q) ≤ 140*(q*139) := Nat.mul_le_mul_left 140 hq2
  have hqscaled : 139*q ≤ 139*139 := Nat.mul_le_mul_left 139 hqle
  have hpoly : 140*(q*q) ≤ 19321*q + 19321 := by
    nlinarith [hq2scaled, hqscaled]
  have hlin : 19461 * q^(2*e) ≤
      19321 * (q^(2*e) + q^(2*e-1) + q^(2*e-2)) := by
    rw [hpow1, hpow2]
    have hmul := Nat.mul_le_mul_right (q^(2*e-2)) hpoly
    calc
      19461 * (q^2 * q^(2*e-2)) =
          19321 * (q^2 * q^(2*e-2)) +
            140 * (q*q) * q^(2*e-2) := by ring
      _ ≤ 19321 * (q^2 * q^(2*e-2)) +
            (19321*q + 19321) * q^(2*e-2) := by
        exact Nat.add_le_add_left hmul _
      _ = 19321 * (q^2 * q^(2*e-2) +
            q * q^(2*e-2) + q^(2*e-2)) := by ring
  calc
    19461 * q^(2*e) ≤
        19321 * (q^(2*e) + q^(2*e-1) + q^(2*e-2)) := hlin
    _ ≤ 19321 * (∑ i ∈ Finset.range (2*e + 1), q^i) :=
      Nat.mul_le_mul_left 19321 hlast
