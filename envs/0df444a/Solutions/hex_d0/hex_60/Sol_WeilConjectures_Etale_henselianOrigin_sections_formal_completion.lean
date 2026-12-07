-- Prove2me | solution 1 for WeilConjectures.Etale.henselianOrigin_sections_formal_completion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:59:43.827371+00:00
-- url     : https://prove2.me/submissions/6651f72c-9864-451c-96dc-1486ae2acfc4

import Mathlib
import Theorems.hex_0d.hex_e9.Thm_Polynomial_henselianOrigin_completion_powerSeries_flat
import Theorems.hex_b3.hex_d5.Thm_WeilConjectures_Etale_henselianOrigin_finiteEtale_sections_extension
import Theorems.hex_3e.hex_46.Thm_WeilConjectures_Etale_completed_cover_cartesian
import Theorems.hex_bc.hex_0a.Thm_WeilConjectures_Etale_sections_pushout_of_top_comparison
import Theorems.hex_19.hex_1d.Thm_WeilConjectures_Etale_tensor_sections_equiv_of_pushout

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.henselianOrigin_sections_formal_completion`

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

set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped TensorProduct

namespace WeilConjectures.Etale

private lemma sections_pushout_normalized
    {R S : Type u} [ringR : CommRing R] [ringS : CommRing S] [algebraRS : Algebra R S]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (H : IsPushout (CommRingCat.ofHom (sectionRingMap f))
      (CommRingCat.ofHom (sectionRingMap (formalBaseMorphism (R := R) (S := S))))
      (pullback.fst f (formalBaseMorphism (R := R) (S := S))).appTop
      (pullback.snd f (formalBaseMorphism (R := R) (S := S))).appTop) :
    IsPushout (CommRingCat.ofHom (sectionRingMap f)) (CommRingCat.ofHom (algebraMap R S))
      (pullback.fst f (formalBaseMorphism (R := R) (S := S))).appTop
      (CommRingCat.ofHom (sectionRingMap
        (pullback.snd f (formalBaseMorphism (R := R) (S := S))))) := by
  refine H.of_iso (Iso.refl _) (Iso.refl _) (Scheme.ΓSpecIso (.of S)) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · change (Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop ≫
        (Scheme.ΓSpecIso (.of S)).hom = (𝟙 _) ≫ CommRingCat.ofHom (algebraMap R S)
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · change (pullback.snd f _).appTop ≫ (𝟙 _) =
      (Scheme.ΓSpecIso (.of S)).hom ≫ (Scheme.ΓSpecIso (.of S)).inv ≫ (pullback.snd f _).appTop
    rw [Category.comp_id, Iso.hom_inv_id_assoc]

set_option maxHeartbeats 300000 in

/-- Sections of a finite étale cover of $V'$ after completion -/
theorem _root_.solution
    (A : Type) [hA : CommRing A] [hHensel : HenselianLocalRing A]
    [hClosed : IsSepClosed (IsLocalRing.ResidueField A)]
    [hNoeth : IsNoetherianRing A] [hDomain : IsDomain A] [hNormal : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    ∃ eCompletion : AdicCompletion (Polynomial.henselianVariableIdeal A)
        (Polynomial.henselianOrigin A) ≃+* PowerSeries A,
      (∀ n z, Polynomial.henselianPowerQuotientEquiv A n
          (Polynomial.henselianCompletionEval A n z) =
        Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n)
          (PowerSeries.trunc n (eCompletion z))) ∧
      Function.Injective (formalCompletionMap A eCompletion) ∧
      (formalCompletionMap A eCompletion).Flat ∧
      (let R := Polynomial.henselianOrigin A
       let S := PowerSeries A
       letI completionAlgebra : Algebra R S := (formalCompletionMap A eCompletion).toAlgebra
       let q : Spec (.of R) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A R))
       let U := q ⁻¹ᵁ V
       ∀ {Vprime : Scheme.{0}} (π : Vprime ⟶ U.toScheme)
         [finiteCover : IsFinite π] [etaleCover : Etale π],
         let f := π ≫ U.ι
         let g := formalBaseMorphism (R := R) (S := S)
         let Vhat := completedCover (S := S) π
         let fhat := pullback.snd f g
         letI sectionAlgebra : Algebra R Γ(Vprime, ⊤) := (sectionRingMap f).toAlgebra
         letI tensorCompletedAlgebra : Algebra S (Γ(Vprime, ⊤) ⊗[R] S) :=
           Algebra.TensorProduct.rightAlgebra
         letI completedSectionAlgebra : Algebra S Γ(Vhat, ⊤) := (sectionRingMap fhat).toAlgebra
         ∃ e : (Γ(Vprime, ⊤) ⊗[R] S) ≃ₐ[S] Γ(Vhat, ⊤),
           e.toRingHom = sectionTensorMap (S := S) f ∧
           (∀ b s, e (b ⊗ₜ[R] s) = (pullback.fst f g).appTop b * sectionRingMap fhat s) ∧
           IsPullback Vhat.toSpecΓ (completedCoverToOpen (S := S) π)
             (sectionCoverMap fhat) (completedPuncturedOpen (S := S) U).ι)  := by
  obtain ⟨eCompletion, htrunc, hinj, hflat⟩ :=
    Polynomial.henselianOrigin_completion_powerSeries_flat A
  refine ⟨eCompletion, htrunc, hinj, hflat, ?_⟩
  dsimp only
  let R := Polynomial.henselianOrigin A
  let S := PowerSeries A
  let completionAlgebra : Algebra R S := (formalCompletionMap A eCompletion).toAlgebra
  let q : Spec (.of R) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A R))
  let U := q ⁻¹ᵁ V
  intro Vprime π finiteCover etaleCover
  let f := π ≫ U.ι
  let g := formalBaseMorphism (R := R) (S := S)
  let Vhat := completedCover (S := S) π
  let fhat := pullback.snd f g
  let sectionAlgebra : Algebra R Γ(Vprime, ⊤) := (sectionRingMap f).toAlgebra
  let tensorCompletedAlgebra : Algebra S (Γ(Vprime, ⊤) ⊗[R] S) :=
    Algebra.TensorProduct.rightAlgebra
  let completedSectionAlgebra : Algebra S Γ(Vhat, ⊤) := (sectionRingMap fhat).toAlgebra

  obtain ⟨hCartesian, hBaseChange⟩ :=
    henselianOrigin_finiteEtale_sections_extension A V hV π
  let completionFlat : Flat g := Flat.SpecMap_iff.mpr hflat
  let powerSeriesNoetherian : IsNoetherianRing S := inferInstance
  let completedBaseNoetherian : IsLocallyNoetherian (Spec (.of S)) := inferInstance
  let W : (Spec (.of S)).affineOpens := ⟨⊤, isAffineOpen_top (Spec (.of S))⟩
  let topComparison : IsIso (sectionBaseChange f ((Spec (.of S)).topIso.hom ≫ g)) :=
    hBaseChange (Spec (.of S)) g W
  have HΓ := WeilConjectures.Etale.sections_pushout_of_top_comparison f g
  have Hsections := sections_pushout_normalized (R := R) (S := S)
    (algebraRS := completionAlgebra) f HΓ
  have T := WeilConjectures.Etale.tensor_sections_equiv_of_pushout (R := R) (S := S)
    (algebraRS := completionAlgebra) f Hsections
  dsimp only at T
  obtain ⟨e, he, hpure⟩ := T
  exact ⟨e, he, hpure, WeilConjectures.Etale.completed_cover_cartesian (S := S) π hCartesian Hsections⟩

end WeilConjectures.Etale
end

end
