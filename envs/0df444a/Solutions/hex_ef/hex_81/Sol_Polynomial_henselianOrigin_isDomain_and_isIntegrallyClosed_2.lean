-- Prove2me | solution 2 for Polynomial.henselianOrigin_isDomain_and_isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:38.789607+00:00
-- url     : https://prove2.me/submissions/63a64d7e-12d8-4460-ab9a-a9fe5c183568

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Theorems.hex_f7.hex_12.Thm_Polynomial_localizationAtPrime_isDomain_local_normal
import Theorems.hex_71.hex_3b.Thm_WeilConjectures_Etale_localHenselization_isDomain_and_isIntegrallyClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianOrigin_isDomain_and_isIntegrallyClosed`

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

universe u

open Polynomial in

/-- $R\langle t\rangle$ is a normal domain -/
theorem _root_.solution
    (R : Type u) [instRing : CommRing R] [instLocal : IsLocalRing R]
    [instDomain : IsDomain R] [instNormal : IsIntegrallyClosed R] :
    IsDomain (Polynomial.henselianOrigin R) ∧
      IsIntegrallyClosed (Polynomial.henselianOrigin R) := by
  obtain ⟨hDomain, hLocal, hNormal⟩ :=
    Polynomial.localizationAtPrime_isDomain_local_normal R (Polynomial.originPolynomialIdeal R)
  let instOriginDomain : IsDomain (Polynomial.originPolynomialLocalization R) := hDomain
  let instOriginLocal : IsLocalRing (Polynomial.originPolynomialLocalization R) := hLocal
  let instOriginNormal : IsIntegrallyClosed (Polynomial.originPolynomialLocalization R) := hNormal
  exact WeilConjectures.Etale.localHenselization_isDomain_and_isIntegrallyClosed
    (Polynomial.originPolynomialLocalization R)
end

end
