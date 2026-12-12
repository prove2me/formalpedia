-- Prove2me | solution 2 for TapeMulV2.unpaid_entropy_pell_upper
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:47:56.096181+00:00
-- url     : https://prove2.me/submissions/196dd0a0-3834-44ff-a522-054a3e6a239a

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_9e.hex_0c.Thm_TapeMulV2_int_pow_two_eq
import Theorems.hex_c9.hex_97.Thm_TapeMulV2_neg_one_pow_two_mul
import Theorems.hex_8d.hex_88.Thm_TapeMulV2_pellPair_identity
import Theorems.hex_25.hex_4b.Thm_TapeMulV2_pellPair_pos

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (k p q : Nat) (hpq : p < q)
    (hbar : 2 * (q - p) * (q - p) > q * q) :
    (pellPair (2 * k + 1)).1 * p < ((pellPair (2 * k + 1)).1 - (pellPair (2 * k + 1)).2) * q := by
  have hid := pellPair_identity (2 * k + 1)
  have hpow : (-1 : Int) ^ (2 * k + 1 + 1) = 1 := by
    have hev : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hev]; exact neg_one_pow_two_mul (k + 1)
  rw [hpow, int_pow_two_eq, int_pow_two_eq] at hid
  have hPQ : (pellPair (2 * k + 1)).2 ≤ (pellPair (2 * k + 1)).1 ∧ 1 ≤ (pellPair (2 * k + 1)).2 :=
    pellPair_pos (2 * k + 1)
  generalize hP_eq : (pellPair (2 * k + 1)).1 = P at *
  generalize hQ_eq : (pellPair (2 * k + 1)).2 = Q at *
  have hP2_int : ((P * P : Nat) : Int) = ((2 * (Q * Q) + 1 : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    omega
  have hP2_nat : P * P = 2 * (Q * Q) + 1 := Int.ofNat.inj hP2_int
  have hstrict : Q * q < P * (q - p) := by
    match Nat.lt_or_ge (Q * q) (P * (q - p)) with
    | Or.inl hlt => exact hlt
    | Or.inr hle =>
        have hsq : (P * (q - p)) * (P * (q - p)) ≤ (Q * q) * (Q * q) := Nat.mul_le_mul hle hle
        have hlhs : (P * (q - p)) * (P * (q - p)) = (P * P) * ((q - p) * (q - p)) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (q - p), Nat.mul_comm (q - p) P, Nat.mul_assoc, ← Nat.mul_assoc]
        have hrhs : (Q * q) * (Q * q) = (Q * Q) * (q * q) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc q, Nat.mul_comm q Q, Nat.mul_assoc, ← Nat.mul_assoc]
        rw [hlhs, hrhs, hP2_nat] at hsq
        have h2 : (2 * (Q * Q)) * ((q - p) * (q - p)) = (Q * Q) * (2 * (q - p) * (q - p)) := by
          calc (2 * (Q * Q)) * ((q - p) * (q - p))
              = ((Q * Q) * 2) * ((q - p) * (q - p)) := by rw [Nat.mul_comm 2 (Q * Q)]
            _ = (Q * Q) * (2 * ((q - p) * (q - p))) := Nat.mul_assoc _ _ _
            _ = (Q * Q) * (2 * (q - p) * (q - p)) := by rw [Nat.mul_assoc 2]
        have hgt : (Q * Q) * (q * q) < (Q * Q) * (2 * (q - p) * (q - p)) :=
          Nat.mul_lt_mul_of_pos_left hbar (Nat.mul_pos hPQ.2 hPQ.2)
        rw [Nat.add_mul, Nat.one_mul, h2] at hsq
        omega
  have hmul_sub : (P - Q) * q = P * q - Q * q := Nat.sub_mul P Q q
  have hmul_qp : P * (q - p) = P * q - P * p := Nat.mul_sub_left_distrib P q p
  have hPp_le : P * p ≤ P * q := Nat.mul_le_mul_left P (Nat.le_of_lt hpq)
  have hQq_le : Q * q ≤ P * q := Nat.mul_le_mul_right q hPQ.1
  omega
