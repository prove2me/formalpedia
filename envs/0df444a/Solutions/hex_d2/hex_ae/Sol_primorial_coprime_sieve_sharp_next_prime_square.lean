-- Prove2me | solution 1 for primorial_coprime_sieve_sharp_next_prime_square
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T12:55:23.609588+00:00
-- url     : https://prove2.me/submissions/816bf0db-6426-4862-98ce-9d3e397d3765

import Mathlib

theorem solution (B W : ℕ) (hW : ∀ p : ℕ, p.Prime → (p ∣ W ↔ p ≤ B))
    (q : ℕ) (hq : q.Prime) (hnext : B < q)
    (hfirst : ∀ p : ℕ, p.Prime → B < p → q ≤ p) :
    (∀ m : ℕ, 1 < m → m < q^2 → m.Coprime W → m.Prime) ∧
    ((q^2).Coprime W ∧ ¬(q^2).Prime) := by
  constructor
  · intro m hm hlt hc
    by_contra hp
    have p := Nat.minFac_prime (show m≠1 by omega)
    have hd := Nat.minFac_dvd m
    have hno : ¬m.minFac ∣ W := fun h => p.not_dvd_one (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd hd h)
    have low := hfirst _ p (by by_contra! h; exact hno ((hW _ p).2 h))
    have up := Nat.minFac_sq_le_self (by omega) hp
    nlinarith [Nat.mul_self_le_mul_self low]
  · have hc := (Nat.Prime.coprime_iff_not_dvd hq).2 (by rw [hW _ hq]; omega)
    refine ⟨hc.pow_left 2, ?_⟩
    rw [pow_two]
    exact Nat.not_prime_mul hq.ne_one hq.ne_one
