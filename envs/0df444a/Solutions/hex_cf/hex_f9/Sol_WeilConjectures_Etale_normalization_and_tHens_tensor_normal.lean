-- Prove2me | solution 1 for WeilConjectures.Etale.normalization_and_tHens_tensor_normal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:18:53.366426+00:00
-- url     : https://prove2.me/submissions/96c74d9f-f9fd-4b06-9812-fda687f5aea8

import Mathlib
import Theorems.hex_ef.hex_81.Thm_Polynomial_henselianOrigin_isDomain_and_isIntegrallyClosed
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Theorems.hex_ab.hex_13.Thm_WeilConjectures_Etale_exists_pairHenselization_origin_algEquiv
import Theorems.hex_62.hex_45.Thm_WeilConjectures_Etale_finite_domain_strictHenselian
import Theorems.hex_cb.hex_d4.Thm_WeilConjectures_Etale_tHens_maximalIdeal_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.normalization_and_tHens_tensor_normal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Normalization in a finite separable extension of a strictly henselian normal domain -/
theorem _root_.solution (A F F₂ : Type) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [Field F] [Algebra A F] [IsFractionRing A F] [Field F₂]
    [Algebra F F₂] [Algebra A F₂] [IsScalarTower A F F₂] [FiniteDimensional F F₂]
    [Algebra.IsSeparable F F₂] :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    Module.Finite A (integralClosure A F₂) ∧ IsNoetherianRing (integralClosure A F₂) ∧
      IsIntegrallyClosed (integralClosure A F₂) ∧
      ∃ h : HenselianLocalRing (integralClosure A F₂),
        letI := h
        IsSepClosed (ResidueField (integralClosure A F₂)) ∧
        IsDomain (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂) ∧
        IsNoetherianRing (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂) ∧
        IsIntegrallyClosed (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂) := by
  letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
  set C := integralClosure A F₂
  haveI hfin : Module.Finite A C := IsIntegralClosure.finite A F F₂ C
  haveI hnoeth : IsNoetherianRing C := IsNoetherianRing.of_finite A C
  haveI hnorm : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension F
  obtain ⟨localC, henselC, sepC⟩ := finite_domain_strictHenselian A C
  letI := localC
  letI := henselC
  refine ⟨hfin, hnoeth, hnorm, henselC, sepC, ?_⟩
  obtain ⟨e₁⟩ := tHens_maximalIdeal_baseChange A C
  obtain ⟨e₂⟩ := exists_pairHenselization_origin_algEquiv C
  obtain ⟨hdom, hic⟩ := Polynomial.henselianOrigin_isDomain_and_isIntegrallyClosed C
  let e : THens A (maximalIdeal A) ⊗[A] C ≃+* Polynomial.henselianOrigin C :=
    e₁.trans e₂.toRingEquiv
  haveI : IsNoetherianRing (THens C (maximalIdeal C)) :=
    WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization _
  refine ⟨Function.Injective.isDomain e.toRingHom e.injective,
    isNoetherianRing_of_ringEquiv _ e₁.symm, hic.of_equiv e.symm⟩

end WeilConjectures.Etale
end

end
