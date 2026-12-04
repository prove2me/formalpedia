-- Prove2me | solution 1 for edenic_semiprime_infinite_iff_twin_prime_infinite
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-12-04T03:10:24.035309+00:00
-- url     : https://prove2.me/submissions/8995a084-1e78-4004-859b-73bc8d48137d

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime

/-! # Milestone 1 — the Edenic semiprime family is infinite iff the twin primes are

Target `edenic_semiprime_infinite_iff_twin_prime_infinite`.

The map `p ↦ p (p + 2)` is a bijection from the twin primes onto the Edenic semiprimes, so
infinitude transports across it in both directions.  Injectivity rests on
`p (p + 2) + 1 = (p + 1) ^ 2`, which turns the product into a perfect square that `Nat.sqrt`
recovers; surjectivity is definitional unpacking of `IsEdenicSemiprime`. -/

/-- The Edenic semiprimes are the images of the twin primes under `p ↦ p (p + 2)`. -/
private lemma edenic_set_eq_image :
    {n : ℕ | IsEdenicSemiprime n} =
      (fun p : ℕ => p * (p + 2)) '' {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨p, hp, hp2, hn⟩
    exact ⟨p, ⟨hp, hp2⟩, hn.symm⟩
  · rintro ⟨p, hmem, hn⟩
    exact ⟨p, hmem.1, hmem.2, hn.symm⟩

/-- `p ↦ p (p + 2)` is injective on the twin primes. -/
private lemma edenic_map_injOn :
    Set.InjOn (fun p : ℕ => p * (p + 2)) {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
  intro x _ y _ hfeq
  have heq : x * (x + 2) = y * (y + 2) := hfeq
  have h1 : x * (x + 2) + 1 = (x + 1) ^ 2 := by ring
  have h2 : y * (y + 2) + 1 = (y + 1) ^ 2 := by ring
  have h3 : (x + 1) ^ 2 = (y + 1) ^ 2 := by rw [← h1, ← h2, heq]
  have h4 : x + 1 = y + 1 := by
    calc
      x + 1 = Nat.sqrt ((x + 1) ^ 2) := (Nat.sqrt_eq' (x + 1)).symm
      _ = Nat.sqrt ((y + 1) ^ 2) := by rw [h3]
      _ = y + 1 := Nat.sqrt_eq' (y + 1)
  omega

theorem solution :
    {n : ℕ | IsEdenicSemiprime n}.Infinite ↔
      {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  rw [edenic_set_eq_image]
  exact Set.infinite_image_iff edenic_map_injOn
