-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_shriek_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:25:48.338955+00:00
-- url     : https://prove2.me/submissions/8c0ad834-8c19-4cd6-8d9d-01226e02001f

import Mathlib
import Definitions.hex_4a.hex_dc.Def_WeilConjectures_Etale_BaseChangeEtaleHeavy
import Definitions.hex_fc.hex_e4.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy2
import Definitions.hex_39.hex_99.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy1
import Definitions.hex_ed.hex_7e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy1
import Definitions.hex_33.hex_93.Def_WeilConjectures_TraceFormula_FinitenessRadicialHenselHeavy2
import Definitions.hex_42.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessSteinGenAssemblyHeavy
import Theorems.hex_0c.hex_08.Thm_WeilConjectures_TraceFormula_Finiteness_isFiniteLocallyConstant_of_pullback_univHomeo

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_shriek_pushforward`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.IndEtalePresentation.etaleMorphismProperty WeilConjectures.Etale.IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private IndEtalePresentation.etaleMorphismProperty IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

attribute [instance] IndEtalePresentation.categoryIndex IndEtalePresentation.filteredIndex

namespace IndEtalePresentation
open private etaleMorphismProperty etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

private instance instSolutionAux1 : etaleMorphismProperty.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := RingHom.Etale)).mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux2 : MorphismProperty.PreIndSpreads.{u} etaleMorphismProperty.{u} :=
  etalePreIndSpreads

private instance instSolutionAux3 : etaleMorphismProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

end IndEtalePresentation

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux4 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux5 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux6 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux7 : etaleProperty.RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

private instance instSolutionAux8 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.Henselization.S WeilConjectures.Etale.Henselization.algebra_S WeilConjectures.Etale.Henselization.commRing_S WeilConjectures.Etale.Henselization.idealJ WeilConjectures.Etale.Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private Henselization.S Henselization.algebra_S Henselization.commRing_S Henselization.idealJ Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair


universe u

variable {A C : Type u} [CommRing A] [CommRing C]

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization
open private S algebra_S commRing_S idealJ submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures.Etale

universe u

section Criterion

open Polynomial
open MvPolynomial Ideal Quotient Algebra

variable {R : Type u} [CommRing R] (f : R[X])

private instance instSolutionAux9 : IsStandardSmoothOfRelativeDimension 0 R (S f) := by
  unfold S
  constructor
  use (Fin 2), (Fin 2), inferInstance, inferInstance, (submersivePresentationS f)
  simp [Presentation.dimension]

end Criterion

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

section Over

variable {K : Type}
  [Field K]
  {A : Type}
  [CommRing A]
  [Algebra K A]
  {D0 : Scheme.{0}}
  {i0 : D0 ⟶ P1 A}
  [IsClosedImmersion i0]
  {U' : Scheme.{0}}
  {p : U' ⟶ (openCompl i0).toScheme}
  [IsFinite p]
  [AlgebraicGeometry.Etale p]
  (E : ElemFibOfFiniteEtale K A i0 p)

variable [PerfectField K] [IsDomain A] [Algebra.FiniteType K A]

end Over

/-- Generic constancy for a pushed-forward constant sheaf -/
theorem _root_.solution (hNF : NormalizationFiniteHyp)
    (hRS : RadicialSmoothHyp) (K : Type) [Field K] [PerfectField K]
    (A : Type) [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] [IsFinite (i0 ≫ P1.π A)]
    [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme)
    [IsFinite p] [AlgebraicGeometry.Etale p] [AlgebraicGeometry.IsIntegral U']
    (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) :
    ∃ a : A, a ≠ 0 ∧ ∀ q, IsFiniteLocallyConstant ((smallEtalePullback (ιAway a)).obj
      ((higherDirectImage (P1.π A) q).obj
        ((shriek (jCompl i0)).obj ((smallEtalePushforward p).obj
          (const U' (TorsionColim.zmodAb.{0} n)))))) := by
  obtain ⟨E⟩ := exists_elemFib_of_finiteEtale hNF hRS K A i0 p
  refine ⟨E.a, E.ne_zero, fun q ↦ ?_⟩
  let B := Localization.Away E.a
  have : IsDomain B :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors E.ne_zero)
  have hE := E.rad.isFiniteRadicialExt E.ne_zero
  let G := (shriek (jCompl i0)).obj ((smallEtalePushforward p).obj
    (const U' (TorsionColim.zmodAb.{0} n)))
  let Ga := (smallEtalePullback (P1.bcMap A B)).obj G

  have ecomp : (smallEtalePullback (P1.bcMap B E.rad.A')).obj Ga ≅
      (smallEtalePullback (P1.bcMap A E.rad.A')).obj G :=
    ((smallEtalePullbackComp (P1.bcMap B E.rad.A') (P1.bcMap A B)).app G).symm ≪≫
      (pullbackEqIso (P1_bcMap_comp A B E.rad.A').symm).app G
  have h1 : IsFiniteLocallyConstant ((higherDirectImage (P1.π E.rad.A') q).obj
      ((smallEtalePullback (P1.bcMap B E.rad.A')).obj Ga)) :=
    (isFiniteLocallyConstant_iso ((higherDirectImage _ q).mapIso ecomp)).mpr
      (E.lcc_higherDirectImage_bc n hn q)

  have := isIso_higherDirectImageBaseChange_P1_of_isFiniteRadicialExt hE q Ga
  have h2 : IsFiniteLocallyConstant ((smallEtalePullback (specExt B E.rad.A')).obj
      ((higherDirectImage (P1.π B) q).obj Ga)) :=
    (isFiniteLocallyConstant_iso (asIso (higherDirectImageBaseChange
      (P1.isPullback_bcMap B E.rad.A') q Ga))).mpr h1
  have : IsIntegralHom (specExt B E.rad.A') := isIntegralHom_spec hE
  have : UniversallyInjective (specExt B E.rad.A') := universallyInjective_spec hE
  have : Surjective (specExt B E.rad.A') := surjective_spec hE
  have h3 : IsFiniteLocallyConstant ((higherDirectImage (P1.π B) q).obj Ga) :=
    isFiniteLocallyConstant_of_pullback_univHomeo (specExt B E.rad.A')
      (etaleLocalLiftHyp_of_isFiniteRadicialExt hE) _ h2

  exact (isFiniteLocallyConstant_iso (asIso (higherDirectImageBaseChange
    (P1.isPullback_bcMap A B) q G))).mpr h3

end WeilConjectures.TraceFormula.Finiteness
end

end
