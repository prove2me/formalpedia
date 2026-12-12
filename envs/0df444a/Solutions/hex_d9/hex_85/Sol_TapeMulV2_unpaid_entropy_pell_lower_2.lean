-- Prove2me | solution 2 for TapeMulV2.unpaid_entropy_pell_lower
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:48:13.308194+00:00
-- url     : https://prove2.me/submissions/3e6cbfd0-d348-483f-94a5-dbe6174b0001

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_9e.hex_0c.Thm_TapeMulV2_int_pow_two_eq
import Theorems.hex_c9.hex_97.Thm_TapeMulV2_neg_one_pow_two_mul
import Theorems.hex_8d.hex_88.Thm_TapeMulV2_pellPair_identity
import Theorems.hex_25.hex_4b.Thm_TapeMulV2_pellPair_pos

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (k p q : Nat) (hq : 1 ≤ q)
    (hsuff : (pellPair (2 * k)).1 * p ≤ ((pellPair (2 * k)).1 - (pellPair (2 * k)).2) * q) :
    p < q ∧ 2 * (q - p) * (q - p) > q * q := by
  have hid := pellPair_identity (2 * k)
  have hpow : (-1 : Int) ^ (2 * k + 1) = -1 := by
    rw [Int.pow_succ, neg_one_pow_two_mul k]; decide
  rw [hpow, int_pow_two_eq, int_pow_two_eq] at hid
  have hPQ : (pellPair (2 * k)).2 ≤ (pellPair (2 * k)).1 ∧ 1 ≤ (pellPair (2 * k)).2 :=
    pellPair_pos (2 * k)
  generalize hP_eq : (pellPair (2 * k)).1 = P at *
  generalize hQ_eq : (pellPair (2 * k)).2 = Q at *
  have hP2_int : ((P * P + 1 : Nat) : Int) = ((2 * (Q * Q) : Nat) : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    omega
  have hP2_nat : P * P + 1 = 2 * (Q * Q) := Int.ofNat.inj hP2_int
  have hP_pos : 1 ≤ P := Nat.le_trans hPQ.2 hPQ.1
  have hpq : p < q := by
    match Nat.lt_or_ge p q with
    | Or.inl hlt => exact hlt
    | Or.inr hqp =>
        have h1 : P * q ≤ P * p := Nat.mul_le_mul_left P hqp
        have h2 : (P - Q) * q < P * q := by
          have : P - Q < P := by omega
          exact Nat.mul_lt_mul_of_pos_right this hq
        omega
  have hQq_le : Q * q ≤ P * (q - p) := by
    have hmul_sub : (P - Q) * q = P * q - Q * q := Nat.sub_mul P Q q
    have hmul_qp : P * (q - p) = P * q - P * p := Nat.mul_sub_left_distrib P q p
    have h1 : P * p ≤ P * q := Nat.mul_le_mul_left P (Nat.le_of_lt hpq)
    have h2 : Q * q ≤ P * q := Nat.mul_le_mul_right q hPQ.1
    omega
  have hsq : (Q * q) * (Q * q) ≤ (P * (q - p)) * (P * (q - p)) := Nat.mul_le_mul hQq_le hQq_le
  have hlhs : (P * (q - p)) * (P * (q - p)) = (P * P) * ((q - p) * (q - p)) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc (q - p), Nat.mul_comm (q - p) P, Nat.mul_assoc, ← Nat.mul_assoc]
  have hrhs : (Q * q) * (Q * q) = (Q * Q) * (q * q) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc q, Nat.mul_comm q Q, Nat.mul_assoc, ← Nat.mul_assoc]
  rw [hlhs, hrhs] at hsq
  have h2sq : (2 * (Q * Q)) * (q * q) ≤ (2 * (P * P)) * ((q - p) * (q - p)) := by
    calc (2 * (Q * Q)) * (q * q)
        = 2 * ((Q * Q) * (q * q)) := Nat.mul_assoc _ _ _
      _ ≤ 2 * ((P * P) * ((q - p) * (q - p))) := Nat.mul_le_mul_left 2 hsq
      _ = (2 * (P * P)) * ((q - p) * (q - p)) := (Nat.mul_assoc _ _ _).symm
  have hlt_factor : (P * P) * (q * q) < (2 * (Q * Q)) * (q * q) := by
    have h1 : P * P < 2 * (Q * Q) := by omega
    exact Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hq hq)
  have hstrict : (P * P) * (q * q) < (P * P) * (2 * (q - p) * (q - p)) := by
    have h2 : (2 * (P * P)) * ((q - p) * (q - p)) = (P * P) * (2 * (q - p) * (q - p)) := by
      calc (2 * (P * P)) * ((q - p) * (q - p))
          = ((P * P) * 2) * ((q - p) * (q - p)) := by rw [Nat.mul_comm 2 (P * P)]
        _ = (P * P) * (2 * ((q - p) * (q - p))) := Nat.mul_assoc _ _ _
        _ = (P * P) * (2 * (q - p) * (q - p)) := by rw [Nat.mul_assoc 2]
    omega
  have hbar : q * q < 2 * (q - p) * (q - p) :=
    Nat.lt_of_mul_lt_mul_left hstrict
  exact ⟨hpq, hbar⟩
