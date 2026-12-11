-- Prove2me | solution 1 for TapeMulV2.unpaid_entropy_pell_upper
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:48.695597+00:00
-- url     : https://prove2.me/submissions/e1c1c231-ea58-414b-a5af-afda956c1ef6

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

theorem solution (k p q : Nat) (hpq : p < q)
    (hbar : 2 * (q - p) * (q - p) > q * q) :
    (pellPair (2 * k + 1)).1 * p < ((pellPair (2 * k + 1)).1 - (pellPair (2 * k + 1)).2) * q := by 
  have hid := TapeMulV2.pellPair_identity (2 * k + 1)
  obtain ⟨hQP, hQ⟩ := aux_pos (2 * k + 1)
  have hm1 : ((-1:ℤ)) ^ (2 * k + 1 + 1) = 1 := by rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
  rw [hm1] at hid
  set P := (pellPair (2 * k + 1)).1
  set Q := (pellPair (2 * k + 1)).2
  zify [hQP, hpq.le] at hbar ⊢
  have hQ' : (1:ℤ) ≤ Q := by exact_mod_cast hQ
  have hqp : (0:ℤ) < q - p := by omega
  have hsq : ((Q:ℤ) * q) ^ 2 < ((P:ℤ) * (q - p)) ^ 2 := by
    nlinarith [mul_pos (show (0:ℤ) < Q * Q by nlinarith) (show (0:ℤ) < 2 * (q - p) * (q - p) - q * q by linarith), mul_pos hqp hqp]
  have h3 : (Q:ℤ) * q < P * (q - p) := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  linarith
