-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.field_and_split_primes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:46:02.379283+00:00
-- url     : https://prove2.me/submissions/98661b1b-f1a0-42fe-b3e1-0b65ec1a2b88

import Mathlib

namespace RLT136QR

theorem two_roots (p : ℕ) (hp : p.Prime) (hm : p ≡ 1 [MOD 17]) :
    ∃ s t : ZMod p, s ≠ t ∧ s ^ 2 - s - 4 = 0 ∧ t ^ 2 - t - 4 = 0 := by
  have := Fact.mk hp
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hp17 : p % 17 = 1 := hm
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp17
  have hsq : IsSquare ((17 : ℕ) : ZMod p) := by
    refine (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := p) (by norm_num) hp2).mp ?_
    have : ((p : ℕ) : ZMod 17) = 1 := by
      rw [← ZMod.natCast_mod, hp17]; simp
    rw [this]; exact ⟨1, by ring⟩
  obtain ⟨x, hx⟩ := hsq
  push_cast at hx
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hp.two_le
    omega
  have h17 : (17 : ZMod p) ≠ 0 := by
    intro h
    have : ((17 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this with rfl
    norm_num at hp17
  have hx0 : x ≠ 0 := by rintro rfl; apply h17; simpa using hx
  refine ⟨(1 + x) / 2, (1 - x) / 2, ?_, ?_, ?_⟩
  · intro h
    apply hx0
    have : (1 + x) = (1 - x) := by
      have := congrArg (· * 2) h; simpa [div_mul_cancel₀ _ h2] using this
    have : 2 * x = 0 := by linear_combination this
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h2
    · exact h'
  · field_simp; linear_combination (-1) * hx
  · field_simp; linear_combination (-1) * hx

theorem field_identities :
    let r := Real.sqrt 17
    let ω := (1 + r) / 2
    let η := (5 + r) / 2
    let ρ := (5 - r) / 2
    ω ^ 2 - ω - 4 = 0 ∧ η = ω + 2 ∧ ρ = 3 - ω ∧ η * ρ = 2 := by
  intro r ω η ρ
  have hs : r ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ω, η, ρ] <;> nlinarith

end RLT136QR

theorem solution :
    (∀ p : ℕ, p.Prime → p ≡ 1 [MOD 17] →
      ∃ s t : ZMod p, s ≠ t ∧ s ^ 2 - s - 4 = 0 ∧ t ^ 2 - t - 4 = 0) ∧
    (let r := Real.sqrt 17
     let ω := (1 + r) / 2
     let η := (5 + r) / 2
     let ρ := (5 - r) / 2
     ω ^ 2 - ω - 4 = 0 ∧ η = ω + 2 ∧ ρ = 3 - ω ∧ η * ρ = 2) :=
  ⟨RLT136QR.two_roots, RLT136QR.field_identities⟩
