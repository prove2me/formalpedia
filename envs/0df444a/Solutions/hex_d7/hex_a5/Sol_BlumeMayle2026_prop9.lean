-- Prove2me | solution 1 for BlumeMayle2026.prop9
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:32:45.171501+00:00
-- url     : https://prove2.me/submissions/d7cbd9a7-d837-4ace-9117-263274e33719

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

open BlumeMayle2026 ArithmeticFunction

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem totient_sigma_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ((p * q).totient : ℤ) = (p - 1) * (q - 1) ∧ (sigma 1 (p * q) : ℤ) = (p + 1) * (q + 1) := by
  have c := (Nat.coprime_primes hp hq).2 hpq
  rw [Nat.totient_mul c, isMultiplicative_sigma.map_mul_of_coprime c, Nat.totient_prime hp,
    Nat.totient_prime hq]
  simp only [sigma_one_apply, hp.sum_divisors, hq.sum_divisors]
  push_cast [Nat.cast_pred hp.pos, Nat.cast_pred hq.pos]
  exact ⟨rfl, rfl⟩

/-- The two-prime analogue of Lemma 10. -/
theorem jump_iff_add_eq_add {n h p q s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (ht : t.Prime) (hpq : p ≠ q) (hst : s ≠ t) (hn : n = p * q) (hnh : n + h = s * t) :
    Jump n h ↔ p + q = s + t := by
  obtain ⟨a1, a2⟩ := totient_sigma_two_primes hp hq hpq
  obtain ⟨b1, b2⟩ := totient_sigma_two_primes hs ht hst
  subst hn
  rw [Jump, hnh]
  zify at hnh ⊢
  rw [a1, a2, b1, b2]
  constructor
  · rintro ⟨j1, j2⟩; linarith
  · intro e; constructor <;> linarith

theorem exists_primes_lt {n : ℕ} (hn : IsSqfreeSemiprime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hn
  rcases hpq.lt_or_gt with h | h
  exacts [⟨p, q, hp, hq, h, rfl⟩, ⟨q, p, hq, hp, h, mul_comm p q⟩]

theorem exists_config_of_jump {n h : ℕ} (hh : 0 < h) (hn : IsSqfreeSemiprime n)
    (hnh : IsSqfreeSemiprime (n + h)) (hj : Jump n h) :
    ∃ p a b : ℕ, b < a ∧ 0 < b ∧ p.Prime ∧ (p + a - b).Prime ∧ (p + a + b).Prime ∧
      (p + 2 * a).Prime ∧ n = p * (p + 2 * a) ∧ n + h = (p + a - b) * (p + a + b) := by
  obtain ⟨p, q, hp, hq, hpq, hn⟩ := exists_primes_lt hn
  obtain ⟨s, t, hs, ht, hst, hnh⟩ := exists_primes_lt hnh
  have hsum := (jump_iff_add_eq_add hp hq hs ht hpq.ne hst.ne hn hnh).1 hj
  have := hp.two_le
  have := hs.two_le
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  have := hs.eq_two_or_odd
  have := ht.eq_two_or_odd
  -- If `p + q` were odd then `p = s = 2`, so `q = t` and `h = 0`.
  have hpar : (p + q) % 2 = 0 := by
    by_contra
    obtain rfl : p = 2 := by omega
    obtain rfl : s = 2 := by omega
    omega
  obtain ⟨a, rfl⟩ : ∃ a, q = p + 2 * a := ⟨(q - p) / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, t = s + 2 * b := ⟨(t - s) / 2, by omega⟩
  have e : (s + b) ^ 2 = (p + a) ^ 2 := by rw [show s + b = p + a by omega]
  have hba : b < a := by
    by_contra hab
    have := Nat.mul_le_mul (not_lt.1 hab) (not_lt.1 hab)
    subst hn
    linarith
  obtain rfl : s = p + a - b := by omega
  rw [show p + a - b + 2 * b = p + a + b by omega] at ht hnh
  exact ⟨p, a, b, hba, by omega, hp, hs, ht, hq, hn, hnh⟩

theorem solution {n h : ℕ} (hh : 0 < h) (hn : IsSqfreeSemiprime n)
    (hnh : IsSqfreeSemiprime (n + h)) :
    (Jump n h ↔ ∃ p a b : ℕ, b < a ∧ 0 < b ∧ p.Prime ∧ (p + a - b).Prime ∧ (p + a + b).Prime ∧
      (p + 2 * a).Prime ∧ n = p * (p + 2 * a) ∧ n + h = (p + a - b) * (p + a + b)) ∧
    (∀ p a b : ℕ, b < a → n = p * (p + 2 * a) → n + h = (p + a - b) * (p + a + b) →
      h = a ^ 2 - b ^ 2) := by
  refine ⟨⟨exists_config_of_jump hh hn hnh, fun ⟨p, a, b, hba, hb, hp, h1, h2, h3, hn', hnh'⟩ =>
    (jump_iff_add_eq_add hp h3 h1 h2 (by omega) (by omega) hn' hnh').2 (by omega)⟩, ?_⟩
  rintro p a b hba rfl hnh'
  obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
  rw [show p + (b + c) - b = p + c by omega] at hnh'
  have : h + b ^ 2 = (b + c) ^ 2 := by nlinarith
  omega
