-- Prove2me | solution 1 for Nishibuchi2026.fibIndex_dvd
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T15:44:43.629764+00:00
-- url     : https://prove2.me/submissions/01241059-1bf9-440f-a89d-45486b747f9f

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

open Nishibuchi2026

namespace A_NishiFib

/-- `ω ^ (n + 1) = F_n + F_{n+1} ω` in `R[ω]/(ω² = 1 + ω)`. -/
lemma omega_pow {R : Type*} [CommRing R] (n : ℕ) :
    (⟨0, 1⟩ : QuadraticAlgebra R 1 1) ^ (n + 1) = ⟨(Nat.fib n : R), (Nat.fib (n + 1) : R)⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [Nat.fib_add_two]

lemma key (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (J : ℤ)
    (hJ : ((5 : ℤ) : ZMod p) ^ (p / 2) = (J : ZMod p)) :
    (2 * (Nat.fib (p - 1) : ZMod p) - 1 = -J) ∧ (2 * (Nat.fib p : ZMod p) = 2 * J) := by
  have : CharP (QuadraticAlgebra (ZMod p) 1 1) p :=
    charP_of_injective_algebraMap (QuadraticAlgebra.algebraMap_injective) p
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hp1 : p - 1 + 1 = p := by have := hp.out.one_lt; omega
  have e2 : 2 * (p / 2) + 1 = p := by omega
  let ω : QuadraticAlgebra (ZMod p) 1 1 := ⟨0, 1⟩
  let s : QuadraticAlgebra (ZMod p) 1 1 := ⟨-1, 2⟩
  have hsdef : s = 2 * ω - 1 := by
    ext <;> simp [s, ω, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hs2 : s ^ 2 = algebraMap (ZMod p) _ ((5 : ℤ) : ZMod p) := by
    ext <;> simp [s, pow_two] <;> norm_num
  have hsp : s ^ p = s * algebraMap (ZMod p) _ (J : ZMod p) := by
    have e : s ^ (2 * (p / 2) + 1) = s * algebraMap (ZMod p) _ (J : ZMod p) := by
      rw [pow_succ, pow_mul, hs2, mul_comm, ← map_pow, hJ]
    rw [e2] at e
    exact e
  have h2p : (2 : QuadraticAlgebra (ZMod p) 1 1) ^ p = 2 := by
    have h2 := congrArg (algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) 1 1))
      (ZMod.pow_card (2 : ZMod p))
    rwa [map_pow, map_ofNat] at h2
  have hfrob : s ^ p = 2 * ω ^ p - 1 := by
    rw [hsdef, sub_pow_char, mul_pow, h2p, one_pow]
  have hω : ω ^ p = ⟨(Nat.fib (p - 1) : ZMod p), (Nat.fib p : ZMod p)⟩ := by
    have := omega_pow (R := ZMod p) (p - 1)
    rw [hp1] at this
    exact this
  rw [hfrob, hω] at hsp
  have hre := congrArg QuadraticAlgebra.re hsp
  have him := congrArg QuadraticAlgebra.im hsp
  simp [s, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hre him
  constructor
  · linear_combination hre
  · rcases him with h | h <;> simp [h]

end A_NishiFib

theorem solution (p : ℕ) (hp : p.Prime) : p ∣ Nat.fib (fibIndex p) := by
  by_cases h2 : p = 2
  · subst h2; norm_num [fibIndex]; decide
  by_cases h5 : p = 5
  · subst h5; norm_num [fibIndex]; decide
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two h2
  have hrec : jacobiSym (p : ℤ) 5 = legendreSym p 5 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact_mod_cast jacobiSym.quadratic_reciprocity_one_mod_four' hodd (by norm_num : 5 % 4 = 1)
  have h5ne : ((5 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have : p ∣ 5 := by exact_mod_cast h
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp this)
  have hJ := (legendreSym.eq_pow p 5).symm
  obtain ⟨hre, him⟩ := A_NishiFib.key p h2 _ hJ
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    have := hp.two_le
    omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [← ZMod.natCast_eq_zero_iff]
  rcases legendreSym.eq_one_or_neg_one p h5ne with hL | hL
  · have hidx : fibIndex p = p - 1 := by
      unfold fibIndex; rw [hrec, hL]; omega
    rw [hidx]
    rw [hL] at hre
    have : (2 : ZMod p) * (Nat.fib (p - 1) : ZMod p) = 2 * 0 := by
      push_cast at hre; linear_combination hre
    exact mul_left_cancel₀ two_ne this
  · have hidx : fibIndex p = p - 1 + 2 := by
      unfold fibIndex; rw [hrec, hL]; omega
    rw [hidx, Nat.fib_add_two, Nat.sub_add_cancel hp1]
    rw [hL] at hre him
    have : (2 : ZMod p) * ((Nat.fib (p - 1) + Nat.fib p : ℕ) : ZMod p) = 2 * 0 := by
      push_cast at hre him ⊢; linear_combination hre + him
    exact mul_left_cancel₀ two_ne this
