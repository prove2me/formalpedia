-- Prove2me | solution 1 for WeilConjectures.Etale.exists_qlzl_character_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:28.275079+00:00
-- url     : https://prove2.me/submissions/b56436ab-df3f-4941-aa60-4c5b19b26f88

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_qlzl_character_ne_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section
universe u v

open WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale

variable (ell : ℕ) [Fact ell.Prime]

private noncomputable def qlzlDivisibility : DivisibleBy (QlZl ell) ℤ := by
  letI padicNatDivisibility : DivisibleBy ℚ_[ell] ℕ :=
    AddGroup.divisibleByNatOfDivisibleByInt ℚ_[ell]
  letI quotientNatDivisibility : DivisibleBy (QlZl ell) ℕ :=
    inferInstanceAs (DivisibleBy (ℚ_[ell] ⧸ (PadicInt.subring ell).toAddSubgroup) ℕ)
  exact AddGroup.divisibleByIntOfDivisibleByNat (QlZl ell)

private def padicQuotientMap : ℚ_[ell] →+ QlZl ell :=
  QuotientAddGroup.mk' (PadicInt.subring ell).toAddSubgroup

private theorem padicQuotientMap_eq_zero (w : ℚ_[ell]) :
    padicQuotientMap ell w = 0 ↔ ∃ b : ℤ_[ell], (b : ℚ_[ell]) = w := by
  change (QuotientAddGroup.mk' (PadicInt.subring ell).toAddSubgroup w) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · intro h
    exact ⟨⟨w, h⟩, rfl⟩
  · rintro ⟨b, rfl⟩
    exact b.2

private def cyclicPadicCharacter (n : ℕ) : ℤ_[ell] →+ QlZl ell :=
  (padicQuotientMap ell).comp
    ((AddMonoidHom.mulRight ((ell : ℚ_[ell]) ^ (n + 1))⁻¹).comp
      (PadicInt.Coe.ringHom (p := ell)).toAddMonoidHom)

private theorem cyclicPadicCharacter_eq_zero (n : ℕ) (b : ℤ_[ell]) :
    cyclicPadicCharacter ell n b = 0 ↔ PadicInt.toZModPow (n + 1) b = 0 := by
  change padicQuotientMap ell
    ((b : ℚ_[ell]) * ((ell : ℚ_[ell]) ^ (n + 1))⁻¹) = 0 ↔ _
  rw [padicQuotientMap_eq_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton']
  have h : (ell : ℚ_[ell]) ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : ell.Prime).ne_zero)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, Subtype.ext ?_⟩
    change (a : ℚ_[ell]) * ((ell : ℤ_[ell]) : ℚ_[ell]) ^ (n + 1) = (b : ℚ_[ell])
    rw [PadicInt.coe_natCast, ha, inv_mul_cancel_right₀ h]
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    change (a : ℚ_[ell]) =
      ((a : ℚ_[ell]) * ((ell : ℤ_[ell]) : ℚ_[ell]) ^ (n + 1)) * _
    rw [PadicInt.coe_natCast, mul_inv_cancel_right₀ h]

private theorem existsFactorQlzl
    {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (phi : A →+ QlZl ell)
    (hphi : ∀ a, f a = 0 → phi a = 0) :
    ∃ psi : B →+ QlZl ell, ∀ a, psi (f a) = phi a := by
  letI quotientIntDivisibility : DivisibleBy (QlZl ell) ℤ := qlzlDivisibility ell
  have hker : f.ker ≤ phi.ker := fun a ha ↦ by
    simpa only [AddMonoidHom.mem_ker] using hphi a ha
  let chi : f.range →+ QlZl ell :=
    (QuotientAddGroup.lift f.ker phi hker).comp
      (QuotientAddGroup.quotientKerEquivRange f).symm.toAddMonoidHom
  obtain ⟨psi, hpsi⟩ :=
    (Module.Baer.of_divisible (QlZl ell)).extension_property_addMonoidHom
      f.range.subtype Subtype.val_injective chi
  refine ⟨psi, fun a ↦ ?_⟩
  have h1 : psi (f a) = chi ⟨f a, a, rfl⟩ := by
    rw [← hpsi]
    rfl
  have h2 : (QuotientAddGroup.quotientKerEquivRange f).symm ⟨f a, a, rfl⟩ =
      (a : A ⧸ f.ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  rw [h1]
  change QuotientAddGroup.lift f.ker phi hker
    ((QuotientAddGroup.quotientKerEquivRange f).symm ⟨f a, a, rfl⟩) = phi a
  rw [h2]
  rfl

/-- $\mathbb Q_\ell/\mathbb Z_\ell$ separates $\ell$-power torsion elements -/
theorem _root_.solution
    {A : Type u} [AddCommGroup A] (x : A) (N : ℕ)
    (hx : (ell ^ N) • x = 0) (hne : x ≠ 0) :
    ∃ chi : A →+ QlZl ell, chi x ≠ 0 := by
  have hp : ell.Prime := Fact.out
  obtain ⟨k, hk, hord⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hx)
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hord
    exact hne hord
  let c : QlZl ell := cyclicPadicCharacter ell (k - 1) 1
  have hkk : k - 1 + 1 = k := by omega
  have hc : c ≠ 0 := by
    change ¬ cyclicPadicCharacter ell (k - 1) 1 = 0
    rw [cyclicPadicCharacter_eq_zero, map_one]
    letI modulusGreaterThanOne : Fact (1 < ell ^ (k - 1 + 1)) :=
      ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
    exact one_ne_zero
  have hcN : (ell ^ k) • c = 0 := by
    change (ell ^ k) • cyclicPadicCharacter ell (k - 1) 1 = 0
    rw [← map_nsmul, cyclicPadicCharacter_eq_zero, nsmul_eq_mul, mul_one, map_natCast,
      ZMod.natCast_eq_zero_iff, hkk]
  obtain ⟨psi, hpsi⟩ := existsFactorQlzl ell (zmultiplesHom A x)
    (zmultiplesHom (QlZl ell) c) (fun n hn ↦ by
      simp only [zmultiplesHom_apply] at hn ⊢
      obtain ⟨m, rfl⟩ : ((ell ^ k : ℕ) : ℤ) ∣ n := by
        rw [← hord]
        exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hn
      rw [mul_comm, ← smul_smul, natCast_zsmul, hcN, smul_zero])
  refine ⟨psi, ?_⟩
  have h := hpsi 1
  simp only [zmultiplesHom_apply, one_zsmul] at h
  rw [h]
  exact hc

end WeilConjectures.Etale
end

end
