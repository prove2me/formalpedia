-- Prove2me | solution 1 for WeilConjectures.Etale.originalLevel_zero_integral_normal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:20.383509+00:00
-- url     : https://prove2.me/submissions/fd5dabfe-a10c-423f-94e5-2293397d71f0

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext
import Theorems.hex_25.hex_30.Thm_WeilConjectures_Etale_bijective_algebraMap_polynomialPowerQuotient_one

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.originalLevel_zero_integral_normal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Polynomial
open WeilConjectures.Etale.FormalCoverTrivializations

namespace WeilConjectures.Etale

/-- The level-zero subscheme of $V'$ is integral and normal -/
theorem _root_.solution (R : Type) [CommRing R] [HenselianLocalRing R]
    [IsDomain R] [IsIntegrallyClosed R] (V : TopologicalSpace.Opens (PrimeSpectrum R))
    (hV : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ V) :
    ∃ (_ : IsIntegral (originalLevel R V 0)),
      (∀ x : originalLevel R V 0, IsDomain ((originalLevel R V 0).presheaf.stalk x) ∧
        IsIntegrallyClosed ((originalLevel R V 0).presheaf.stalk x)) ∧
      Function.Injective (Spec.preimage ((originalLevel R V 0).fromSpecStalk
        (genericPoint (originalLevel R V 0)) ≫ pullback.snd (originalOpen R V).ι
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (henselianPowerIdeal R (0 + 1))))))).hom := by
  classical
  set Q := henselianPowerQuotient R (0 + 1)
  set X := originalLevel R V 0
  set mk := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (henselianPowerIdeal R (0 + 1))))
  set p₂ : X ⟶ Spec (CommRingCat.of Q) := pullback.snd (originalOpen R V).ι mk

  have hφ : Function.Bijective (algebraMap R Q) := by
    have e := Polynomial.henselianPowerQuotientEquiv R 1
    have : ⇑(algebraMap R Q) = ⇑e.symm ∘ ⇑(algebraMap R (polynomialPowerQuotient R 1)) := by
      funext a
      exact (e.symm.commutes a).symm
    rw [this]
    exact e.symm.bijective.comp (bijective_algebraMap_polynomialPowerQuotient_one R)
  let eQ : R ≃+* Q := RingEquiv.ofBijective (algebraMap R Q) hφ
  haveI : IsDomain Q := Function.Injective.isDomain eQ.symm.toRingHom eQ.symm.injective
  haveI : IsIntegrallyClosed Q := IsIntegrallyClosed.of_equiv eQ

  haveI : Nonempty X := by
    let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
    haveI : IsIso (CommRingCat.ofHom (algebraMap R Q)) := eQ.toCommRingCatIso.isIso_hom
    obtain ⟨y, hy⟩ := (Spec.map (CommRingCat.ofHom (algebraMap R Q))).surjective η
    have hcomp : mk ≫ Spec.map (CommRingCat.ofHom (algebraMap R (henselianOrigin R))) =
        Spec.map (CommRingCat.ofHom (algebraMap R Q)) := by
      rw [← Spec.map_comp]
      rfl
    have hx : mk y ∈ originalOpen R V := by
      change Spec.map (CommRingCat.ofHom (algebraMap R (henselianOrigin R))) (mk y) ∈ V
      rw [← Scheme.Hom.comp_apply, hcomp, hy]
      exact hV
    obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := (originalOpen R V).ι) (g := mk) ⟨mk y, hx⟩ y rfl
    exact ⟨p⟩
  haveI : IsIntegral X := isIntegral_of_isOpenImmersion p₂
  refine ⟨inferInstance, fun x ↦ ?_, ?_⟩
  ·
    let p : PrimeSpectrum Q := p₂ x
    have hle : p.asIdeal.primeCompl ≤ nonZeroDivisors Q := p.asIdeal.primeCompl_le_nonZeroDivisors
    have hd : IsDomain ((Spec.structureSheaf Q).presheaf.stalk p) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (S := (Spec.structureSheaf Q).presheaf.stalk p) hle
    have hn : IsIntegrallyClosed ((Spec.structureSheaf Q).presheaf.stalk p) :=
      isIntegrallyClosed_of_isLocalization (R := Q) (S := (Spec.structureSheaf Q).presheaf.stalk p) _ hle
    let e := (asIso (p₂.stalkMap x)).commRingCatIsoToRingEquiv
    haveI : IsDomain ((Spec (CommRingCat.of Q)).presheaf.stalk (p₂ x)) := hd
    haveI : IsIntegrallyClosed ((Spec (CommRingCat.of Q)).presheaf.stalk (p₂ x)) := hn
    exact ⟨Function.Injective.isDomain e.symm.toRingHom e.symm.injective,
      IsIntegrallyClosed.of_equiv e⟩
  ·
    have h1 : (Spec.map (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p₂)))
        (closedPoint (X.presheaf.stalk (genericPoint X))) = genericPoint (Spec (CommRingCat.of Q)) := by
      rw [Spec.map_preimage]
      change p₂ (X.fromSpecStalk (genericPoint X) (closedPoint (X.presheaf.stalk (genericPoint X)))) = _
      rw [Scheme.fromSpecStalk_closedPoint, genericPoint_eq_of_isOpenImmersion p₂]
    rw [genericPoint_eq_bot_of_affine] at h1
    have h3 : RingHom.ker (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p₂)).hom = ⊥ := by
      have := congrArg PrimeSpectrum.asIdeal h1
      change Ideal.comap (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p₂)).hom
        (maximalIdeal (X.presheaf.stalk (genericPoint X))) = ⊥ at this
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot] at this
      exact this
    exact (RingHom.injective_iff_ker_eq_bot _).mpr h3

end WeilConjectures.Etale
end

end
