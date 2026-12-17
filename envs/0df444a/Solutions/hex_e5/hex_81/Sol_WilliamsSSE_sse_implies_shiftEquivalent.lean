-- Prove2me | solution 1 for WilliamsSSE.sse_implies_shiftEquivalent
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T12:43:21.998837+00:00
-- url     : https://prove2.me/submissions/fd670e44-23af-44ab-a9cb-8f5916b2a3a4

import Definitions.hex_1e.hex_86.Def_WilliamsSSE_Matrices

set_option autoImplicit false

namespace WilliamsSSE

/-- Lag is allowed to be zero here, so that a chain of length zero
    contributes the pair of identity matrices. -/
def AtLag (A B : Square) (k : ℕ) : Prop :=
  ∃ R : Matrix (Fin A.1) (Fin B.1) ℕ, ∃ S : Matrix (Fin B.1) (Fin A.1) ℕ,
    A.2 * R = R * B.2 ∧ S * A.2 = B.2 * S ∧ R * S = A.2 ^ k ∧ S * R = B.2 ^ k

variable {A B C : Square} {k l : ℕ}

theorem movePower {m n : ℕ} {X : Matrix (Fin m) (Fin m) ℕ}
    {Y : Matrix (Fin n) (Fin n) ℕ} {R : Matrix (Fin m) (Fin n) ℕ}
    (e : X * R = R * Y) (d : ℕ) : X ^ d * R = R * Y ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, ← pow_succ]

theorem Elementary.one (h : Elementary A B) : AtLag A B 1 := by
  obtain ⟨R, S, hA, hB⟩ := h
  exact ⟨R, S, by rw [hA, hB, Matrix.mul_assoc], by rw [hA, hB, Matrix.mul_assoc],
    by rw [pow_one, hA], by rw [pow_one, hB]⟩

theorem AtLag.identity (A : Square) : AtLag A A 0 := by
  exact ⟨1, 1, by simp⟩

theorem AtLag.join (x : AtLag A B k) (y : AtLag B C l) : AtLag A C (k+l) := by
  obtain ⟨R, S, hR, hS, hRS, hSR⟩ := x
  obtain ⟨U, V, hU, hV, hUV, hVU⟩ := y
  refine ⟨R * U, V * S, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hR, Matrix.mul_assoc, hU, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hS, ← Matrix.mul_assoc, hV, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUV, ← Matrix.mul_assoc,
      ← movePower hR, Matrix.mul_assoc, hRS, ← pow_add, Nat.add_comm]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hSR, ← Matrix.mul_assoc,
      ← movePower hV.symm, Matrix.mul_assoc, hVU, ← pow_add]

/-- A positive lag is required even for reflexive pairs. -/
theorem ShiftEquivalent.self (A : Square) : ShiftEquivalent A A :=
  ⟨1, Nat.one_pos, Elementary.one (show Elementary A A from
    ⟨A.2, 1, (Matrix.mul_one _).symm, (Matrix.one_mul _).symm⟩)⟩

end WilliamsSSE

open WilliamsSSE

theorem solution (A B : Square) (h : SSE A B) :
    ShiftEquivalent A B := by
  unfold SSE at h
  induction h with
  | refl => exact ShiftEquivalent.self _
  | tail _ t ih =>
    obtain ⟨k, _, hk⟩ := ih
    exact ⟨k+1, Nat.succ_pos _, AtLag.join hk (Elementary.one t)⟩

