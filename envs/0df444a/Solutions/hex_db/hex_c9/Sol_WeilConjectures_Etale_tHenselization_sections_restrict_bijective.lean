-- Prove2me | solution 1 for WeilConjectures.Etale.tHenselization_sections_restrict_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:18:55.583284+00:00
-- url     : https://prove2.me/submissions/f14cb009-23f8-4c59-84db-4d22baf8fa3e

import Mathlib
import Theorems.hex_ef.hex_81.Thm_Polynomial_henselianOrigin_isDomain_and_isIntegrallyClosed
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Theorems.hex_ab.hex_13.Thm_WeilConjectures_Etale_exists_pairHenselization_origin_algEquiv
import Theorems.hex_72.hex_52.Thm_WeilConjectures_Etale_spec_sections_restrict_bijective_of_codimTwo
import Theorems.hex_a2.hex_9e.Thm_WeilConjectures_Etale_tHenselization_preimage_complement_codimension_two

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tHenselization_sections_restrict_bijective`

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

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures WeilConjectures.Etale in

/-- Hartogs for $A\{t\}$: $H^0(U,\mathcal O)=A\{t\}$ -/
theorem _root_.solution
    (A : Type) [ringA : CommRing A] [localA : IsLocalRing A] [noetherianA : IsNoetherianRing A]
    [domainA : IsDomain A] [normalA : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    let B := THens A (IsLocalRing.maximalIdeal A)
    let q : Spec (.of B) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (tBase A (IsLocalRing.maximalIdeal A)))
    Function.Bijective ((Spec (.of B)).presheaf.map
        (homOfLE (show q ⁻¹ᵁ V ≤ ⊤ from le_top)).op) ∧
      Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Spec (.of B)).presheaf.map (homOfLE (show q ⁻¹ᵁ V ≤ ⊤ from le_top)).op) := by
  dsimp only
  obtain ⟨hOdomain, hOnormal⟩ := Polynomial.henselianOrigin_isDomain_and_isIntegrallyClosed A
  have instOdomain : IsDomain (Polynomial.henselianOrigin A) := hOdomain
  have instOnormal : IsIntegrallyClosed (Polynomial.henselianOrigin A) := hOnormal
  obtain ⟨e⟩ := WeilConjectures.Etale.exists_pairHenselization_origin_algEquiv A
  have instBdomain : IsDomain (THens A (IsLocalRing.maximalIdeal A)) :=
    e.toRingEquiv.toMulEquiv.isDomain (Polynomial.henselianOrigin A)
  have instBnormal : IsIntegrallyClosed (THens A (IsLocalRing.maximalIdeal A)) :=
    IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  have instBnoeth : IsNoetherianRing (THens A (IsLocalRing.maximalIdeal A)) :=
    WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization _
  have hcodim := (WeilConjectures.Etale.tHenselization_preimage_complement_codimension_two
    A V hV).2
  exact WeilConjectures.Etale.spec_sections_restrict_bijective_of_codimTwo
    (THens A (IsLocalRing.maximalIdeal A)) _ hcodim
end

end
