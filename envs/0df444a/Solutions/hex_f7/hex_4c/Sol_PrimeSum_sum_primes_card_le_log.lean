-- Prove2me | solution 1 for PrimeSum.sum_primes_card_le_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-18T14:44:53.647948+00:00
-- url     : https://prove2.me/submissions/b42f8db5-f755-49aa-bf62-1375107c5b67

import Mathlib
import Theorems.hex_60.hex_d9.Thm_PrimeSum_log_halving

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    ∃ s : Multiset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n ∧ s.card ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 6 with h6 | h6
    · interval_cases n
      · exact ⟨{2}, by decide, by decide, by decide⟩
      · exact ⟨{3}, by decide, by decide, by decide⟩
      · exact ⟨{2, 2}, by decide, by decide, by decide⟩
      · exact ⟨{5}, by decide, by decide, by decide⟩
    · obtain ⟨q, hqP, hqgt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
      have hqn : q ≤ n := by omega
      have h2q : n < 2 * q := by omega
      rcases Nat.lt_or_ge 1 (n - q) with h1 | h1
      · -- remainder at least 2: recurse
        obtain ⟨s, hsP, hsum, hcard⟩ := ih (n - q) (by omega) (by omega)
        refine ⟨s + {q}, ?_, ?_, ?_⟩
        · intro p hp
          rcases Multiset.mem_add.1 hp with h' | h'
          · exact hsP p h'
          · rw [Multiset.mem_singleton] at h'
            rw [h']
            exact hqP
        · rw [Multiset.sum_add, Multiset.sum_singleton, hsum]
          omega
        · rw [Multiset.card_add, Multiset.card_singleton]
          have := PrimeSum.log_halving n q (by omega) h2q hqn
          omega
      · -- remainder 0 or 1
        interval_cases h : n - q
        · -- n = q is prime
          have hnq : n = q := by omega
          refine ⟨{n}, ?_, ?_, ?_⟩
          · intro p hp
            rw [Multiset.mem_singleton] at hp
            rw [hp, hnq]
            exact hqP
          · simp
          · simp only [Multiset.card_singleton]
            omega
        · -- n = q + 1, q odd, so n is even: find a prime q2 with n/2 ≤ q2 ≤ n - 2
          obtain ⟨q2, h2P, h2gt, h2le⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2 - 1) (by omega)
          have hqodd : Odd q := hqP.odd_of_ne_two (by omega)
          obtain ⟨k, hk⟩ := hqodd
          have h2n : q2 ≤ n - 2 := by omega
          have h2ge : n / 2 ≤ q2 := by omega
          rcases Nat.lt_or_ge (n / 2) q2 with hlt | hle
          · obtain ⟨s, hsP, hsum, hcard⟩ := ih (n - q2) (by omega) (by omega)
            refine ⟨s + {q2}, ?_, ?_, ?_⟩
            · intro p hp
              rcases Multiset.mem_add.1 hp with h' | h'
              · exact hsP p h'
              · rw [Multiset.mem_singleton] at h'
                rw [h']
                exact h2P
            · rw [Multiset.sum_add, Multiset.sum_singleton, hsum]
              omega
            · rw [Multiset.card_add, Multiset.card_singleton]
              have := PrimeSum.log_halving n q2 (by omega) (by omega) (by omega)
              omega
          · -- q2 = n/2 and n even, so n = q2 + q2
            have hqn2 : q2 = n / 2 := le_antisymm hle h2ge
            have hne : n = q2 + q2 := by omega
            have h3 : 2 ≤ q2 := h2P.two_le
            refine ⟨Multiset.replicate 2 q2, ?_, ?_, ?_⟩
            · intro p hp
              rw [Multiset.mem_replicate] at hp
              rw [hp.2]
              exact h2P
            · rw [Multiset.sum_replicate, nsmul_eq_mul]
              omega
            · rw [Multiset.card_replicate]
              have hpow : 2 ^ 2 ≤ n := by omega
              have := Nat.le_log_of_pow_le (b := 2) (x := 2) (y := n) (by norm_num) hpow
              omega
