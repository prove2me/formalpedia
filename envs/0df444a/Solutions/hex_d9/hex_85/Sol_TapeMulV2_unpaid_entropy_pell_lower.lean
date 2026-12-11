-- Prove2me | solution 1 for TapeMulV2.unpaid_entropy_pell_lower
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:47.70675+00:00
-- url     : https://prove2.me/submissions/2463aea1-6cba-4b26-8418-4f4d936df893

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Mathlib.Tactic
import Theorems.hex_8d.hex_88.Thm_TapeMulV2_pellPair_identity

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem aux_succ (j : Nat) : pellPair (j+1) = ((pellPair j).1 + 2 * (pellPair j).2, (pellPair j).1 + (pellPair j).2) := by
  show (match pellPair j with | (p, q) => (p + 2 * q, p + q)) = _
  rcases pellPair j with ⟨p, q⟩; rfl
theorem aux_pos (j : Nat) : (pellPair j).2 ≤ (pellPair j).1 ∧ 1 ≤ (pellPair j).2 := by
  induction j with
  | zero => decide
  | succ j ih => rw [aux_succ]; simp only; omega

theorem solution (k p q : Nat) (hq : 1 ≤ q)
    (hsuff : (pellPair (2 * k)).1 * p ≤ ((pellPair (2 * k)).1 - (pellPair (2 * k)).2) * q) :
    p < q ∧ 2 * (q - p) * (q - p) > q * q := by 
  have hid := TapeMulV2.pellPair_identity (2 * k)
  obtain ⟨hQP, hQ⟩ := aux_pos (2 * k)
  have hm1 : ((-1:ℤ)) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hm1] at hid
  set P := (pellPair (2 * k)).1
  set Q := (pellPair (2 * k)).2
  have hpq : p < q := by
    by_contra h; push_neg at h
    have : P * q ≤ P * p := Nat.mul_le_mul_left _ h
    have h2 : (P - Q) * q < P * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  refine ⟨hpq, ?_⟩
  zify [hQP, hpq.le] at hsuff ⊢
  have hQ' : (1:ℤ) ≤ Q := by exact_mod_cast hQ
  have h1 : (Q:ℤ) * q ≤ P * (q - p) := by linarith
  have h0 : (0:ℤ) ≤ Q * q := by positivity
  have h2 := mul_le_mul h1 h1 h0 (le_trans h0 h1)
  have hqp : (0:ℤ) < q - p := by omega
  nlinarith [mul_pos hqp hqp]
