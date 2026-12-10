-- Prove2me | solution 2 for GlobalTheory.Mem.PrimesAtLevel.not_both_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:24:08.094483+00:00
-- url     : https://prove2.me/submissions/43fae736-0205-4942-bd68-2827cc14d87f

import Mathlib
set_option autoImplicit false
theorem solution {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hpP : (p : R) ∈ P) (hqP : (q : R) ∈ P) : False := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  have h1 : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    have := Nat.gcd_eq_gcd_ab p q
    rw [hc.gcd_eq_one] at this
    push_cast at this; linarith
  have h2 : (1 : R) = (Nat.gcdA p q : R) * p + (Nat.gcdB p q : R) * q := by
    have := congrArg (Int.cast : ℤ → R) h1
    push_cast at this
    rw [this]; ring
  have : (1 : R) ∈ P := by
    rw [h2]
    exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hqP)
  exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one P).2 this)
