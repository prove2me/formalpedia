-- Prove2me | solution 1 for ClassNumberFormula.ideal_count_norm_prime_pow_of_ramified
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T14:03:15.824052+00:00
-- url     : https://prove2.me/submissions/05eeb218-7a15-40af-9082-ddb91cc90cb1

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Algebra.GroupWithZero.Associated
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

private lemma absNorm_pow_eq {K : Type*} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (n : ℕ) :
    Ideal.absNorm (I ^ n) = Ideal.absNorm I ^ n :=
  map_pow Ideal.absNorm I n

private lemma span_natCast_pow {K : Type*} [Field K] [NumberField K] (p k : ℕ) :
    Ideal.span {((p : 𝓞 K) ^ k)} = Ideal.span {(p : 𝓞 K)} ^ k := by
  simpa using (Ideal.span_singleton_pow (p : 𝓞 K) k).symm

/-- Ideals of norm `p^k` above a ramified prime `(p)=𝔭²` are uniquely `𝔭^k`. -/
theorem solution (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (k : ℕ)
    (𝔭 : Ideal (𝓞 K)) (hpI : 𝔭.IsPrime)
    (hnorm : Ideal.absNorm 𝔭 = p)
    (hfact : Ideal.span {(p : 𝓞 K)} = 𝔭 ^ 2) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) = 1 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have h𝔭0 : 𝔭 ≠ ⊥ := by
    intro h
    have : Ideal.absNorm (⊥ : Ideal (𝓞 K)) = p := by simpa [h] using hnorm
    simp [Ideal.absNorm_bot] at this
    exact hp0 this.symm
  have hprime : Prime 𝔭 := Ideal.prime_of_isPrime h𝔭0 hpI
  have hnorm_pow : Ideal.absNorm (𝔭 ^ k) = p ^ k := by
    rw [absNorm_pow_eq, hnorm]
  have hcard : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨𝔭 ^ k, hnorm_pow⟩, ?_⟩
    intro ⟨I, hI⟩
    apply Subtype.ext
    have hmem : ((p ^ k : ℕ) : 𝓞 K) ∈ I := by
      have := Ideal.absNorm_mem I
      simpa [hI] using this
    have hspan_le : Ideal.span {((p : 𝓞 K) ^ k)} ≤ I := by
      rw [Ideal.span_singleton_le_iff_mem]
      simpa [Nat.cast_pow] using hmem
    have hspan_eq : Ideal.span {((p : 𝓞 K) ^ k)} = 𝔭 ^ (2 * k) := by
      rw [span_natCast_pow, hfact, ← pow_mul]
    have hdvd : I ∣ 𝔭 ^ (2 * k) := by
      rw [Ideal.dvd_iff_le, ← hspan_eq]
      exact hspan_le
    obtain ⟨a, _ha_le, hAssoc⟩ := (dvd_prime_pow hprime (2 * k)).1 hdvd
    have hIeq : I = 𝔭 ^ a := associated_iff_eq.mp hAssoc
    subst hIeq
    have ha : a = k := by
      have : Ideal.absNorm (𝔭 ^ a) = p ^ k := hI
      rw [absNorm_pow_eq, hnorm] at this
      exact (Nat.pow_right_injective hp.two_le).eq_iff.mp this
    exact congrArg (fun n => 𝔭 ^ n) ha
  exact_mod_cast hcard
