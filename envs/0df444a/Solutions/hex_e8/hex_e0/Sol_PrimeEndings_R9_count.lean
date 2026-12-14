-- Prove2me | solution 1 for PrimeEndings.R9_count
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:50:31.147985+00:00
-- url     : https://prove2.me/submissions/b8d29b7b-ede8-4499-80ee-0c34b058e38b

import Mathlib
import Definitions.hex_0d.hex_9e.Def_Paper_Defs_Defs

set_option autoImplicit false

theorem solution (x : ℕ) (hx : 5 ≤ x) :
    ((Finset.range (x + 1)).filter PrimeEndings.Survives).card + 3 = Nat.primeCounting x := by
  have key : ∀ n, PrimeEndings.Survives n ↔ n.Prime ∧ 5 < n := by
    intro n
    constructor
    · rintro ⟨h5, _, h⟩
      refine ⟨?_, h5⟩
      by_contra hn
      have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hsq := Nat.minFac_sq_le_self (by omega) hn
      exact h _ (by have := Nat.minFac_le (show 0 < n by omega); omega)
        (by nlinarith) (Nat.minFac_dvd n) hp
    · rintro ⟨hp, h5⟩
      refine ⟨h5, ?_, ?_⟩
      · have h2 : ¬ 2 ∣ n := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h; omega
        have h5' : ¬ 5 ∣ n := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h; omega
        omega
      · intro p _ hpp hd hq
        have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hd
        subst this
        nlinarith
  have hc : Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hc]
  have hs : (Finset.range (x + 1)).filter PrimeEndings.Survives
      = ((Finset.range (x + 1)).filter Nat.Prime).filter (fun n => ¬ n < 6) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, key]
    constructor
    · rintro ⟨hl, hp, h5⟩
      exact ⟨⟨hl, hp⟩, by omega⟩
    · rintro ⟨⟨hl, hp⟩, h6⟩
      exact ⟨hl, hp, by omega⟩
  have hl : ((Finset.range (x + 1)).filter Nat.Prime).filter (fun n => n < 6) = {2, 3, 5} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hp⟩, h6⟩
      interval_cases n <;> simp_all <;> norm_num at hp
    · rintro (rfl | rfl | rfl) <;> refine ⟨⟨by omega, by norm_num⟩, by norm_num⟩
  rw [hs, ← Finset.card_filter_add_card_filter_not (s := (Finset.filter Nat.Prime (Finset.range (x + 1)))) (fun n => n < 6)] 
  rw [hl]
  simp [add_comm]
