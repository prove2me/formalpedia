-- Prove2me | solution 1 for ShiftedSemigroupCore.pow_sub_one_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:04:45.639903+00:00
-- url     : https://prove2.me/submissions/892006b0-220d-4d47-b1f4-dd0d98aa05af

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
open ShiftedSemigroupCore
theorem solution (d : Nat) (hd : 1 ≤ d) : ∀ k : Nat, 1 ≤ k →
    d ^ k ≤ (d - 1) ^ k + k * d ^ (k - 1) := by
  intro k hk
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d-1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  clear hd hk
  induction j with
  | zero => simp
  | succ j ih =>
    have hle : e ^ (j+1) ≤ (e+1)^(j+1) := Nat.pow_le_pow_left (Nat.le_succ e) _
    rw [Nat.pow_succ (e+1) (j+1), Nat.pow_succ e (j+1)]
    have h3 := Nat.mul_le_mul_right (e+1) ih
    rw [Nat.pow_succ (e+1) j] at *
    generalize (e+1)^j = P at *
    generalize e^(j+1) = E at *
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at *
    omega
