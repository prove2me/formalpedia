-- Prove2me | solution 1 for GlobalTheory.ArcBaseFactor.exists_prime_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T09:46:28.451346+00:00
-- url     : https://prove2.me/submissions/17cbb30f-7538-4aaa-8046-40fd6257a382

import Mathlib
set_option autoImplicit false
theorem solution {R : Type} [CommRing R] (P : Ideal R) [hP : P.IsPrime] (n : ℕ) (hn : n ≠ 0)
    (h : (n : R) ∈ P) : ∃ q : ℕ, q.Prime ∧ (q : R) ∈ P := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => simp at h; exact absurd ((Ideal.eq_top_iff_one P).2 h) hP.ne_top
  | prime p hp => exact ⟨p, hp, h⟩
  | mul a b iha ihb =>
    rw [Nat.cast_mul] at h
    rcases hP.mem_or_mem h with h | h
    · exact iha (by rintro rfl; simp at hn) h
    · exact ihb (by rintro rfl; simp at hn) h
