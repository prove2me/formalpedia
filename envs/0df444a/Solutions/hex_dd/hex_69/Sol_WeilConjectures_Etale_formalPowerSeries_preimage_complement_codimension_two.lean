-- Prove2me | solution 1 for WeilConjectures.Etale.formalPowerSeries_preimage_complement_codimension_two
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:04.474825+00:00
-- url     : https://prove2.me/submissions/07856018-d07b-451e-88e7-57f2be929496

import Mathlib
import Theorems.hex_0d.hex_e9.Thm_Polynomial_henselianOrigin_completion_powerSeries_flat
import Theorems.hex_ab.hex_13.Thm_WeilConjectures_Etale_exists_pairHenselization_origin_algEquiv
import Theorems.hex_a2.hex_9e.Thm_WeilConjectures_Etale_tHenselization_preimage_complement_codimension_two

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.formalPowerSeries_preimage_complement_codimension_two`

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

open private WeilConjectures.Etale.EtaleAlg WeilConjectures.Etale.LargeIndex WeilConjectures.Etale.SmallIndex WeilConjectures.Etale.etaleForget WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp WeilConjectures.Etale.targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private EtaleAlg LargeIndex SmallIndex etaleForget etaleProperty etale_right_of_comp targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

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

private instance etaleAlg_essentiallySmall (A : Type u) [CommRing A] :
    EssentiallySmall.{u} (EtaleAlg A) :=
  essentiallySmall_of_le
    (fun _ _ f hf ↦ RingHom.FiniteType.of_finitePresentation
      ((RingHom.Etale.iff_flat_and_formallyUnramified (f := f.hom)).mp hf).2.2)
    (CommRingCat.of A)

private instance etaleAlg_hasFiniteColimits (A : Type u) [CommRing A] :
    HasFiniteColimits (EtaleAlg A) := by
  infer_instance

private instance etaleForget_preservesFiniteColimits (A : Type u) [CommRing A] :
    PreservesFiniteColimits (etaleForget A) := by
  infer_instance

variable {A C : Type u} [CommRing A] [CommRing C]

private instance largeIndex_essentiallySmall (f : A →+* C) :
    EssentiallySmall.{u} (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasInitial (f : A →+* C) : HasInitial (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasPushouts (f : A →+* C) : HasPushouts (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasFiniteColimits (f : A →+* C) :
    HasFiniteColimits (LargeIndex f) :=
  hasFiniteColimits_of_hasInitial_and_pushouts

private instance largeIndex_filtered (f : A →+* C) : IsFiltered (LargeIndex f) :=
  IsFiltered.of_hasFiniteColimits _

private instance smallIndex_filtered (f : A →+* C) : IsFiltered (SmallIndex f) :=
  IsFiltered.of_equivalence (equivSmallModel (LargeIndex f))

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

open CategoryTheory AlgebraicGeometry IsLocalRing
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

private theorem pair_henselization_origin_equiv
    (A : Type) [hA : CommRing A] [hLocal : IsLocalRing A] :
    ∃ e : THens A (maximalIdeal A) ≃+* Polynomial.henselianOrigin A,
      (∀ a : A, e (tBase A (maximalIdeal A) a) =
        algebraMap A (Polynomial.henselianOrigin A) a) ∧
      (∀ r : (Polynomial A), e (algebraMap (Polynomial A) (THens A (maximalIdeal A)) r) =
        algebraMap (Polynomial A) (Polynomial.henselianOrigin A) r) := by
  obtain ⟨e⟩ := exists_pairHenselization_origin_algEquiv A
  refine ⟨e.toRingEquiv, ?_, ?_⟩
  · intro a
    change e (algebraMap (Polynomial A) (THens A (maximalIdeal A)) (Polynomial.C a)) =
      algebraMap (Polynomial A) (Polynomial.henselianOrigin A) (Polynomial.C a)
    exact e.commutes (Polynomial.C a)
  · intro q
    exact e.commutes q

private theorem height_comap_le_of_goingDown
    (A : Type u) (B : Type v) [hA : CommRing A] [hB : CommRing B]
    [hAB : Algebra A B] [hGoingDown : Algebra.HasGoingDown A B]
    (q : PrimeSpectrum B) :
    (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.height ≤ q.asIdeal.height := by
  let p := PrimeSpectrum.comap (algebraMap A B) q
  have hheight : Order.height p ≤ Order.height q := by
    apply Order.height_le
    intro l hl
    let hOver : q.asIdeal.LiesOver l.last.asIdeal := ⟨by
      rw [hl]
      rfl⟩
    obtain ⟨L, hlen, hlast, _⟩ :=
      Ideal.exists_ltSeries_of_hasGoingDown l q.asIdeal
    have hlastq : L.last = q := by
      simpa using hlast
    have hbound : (L.length : ℕ∞) ≤ Order.height q :=
      Order.length_le_height (le_of_eq hlastq)
    simpa only [hlen] using hbound
  calc
    p.asIdeal.height = Order.height p := PrimeSpectrum.height_eq_orderHeight p
    _ ≤ Order.height q := hheight
    _ = q.asIdeal.height := (PrimeSpectrum.height_eq_orderHeight q).symm

/-- $A\{t\}\to A[[t]]$ is flat and the preimage of $V$ has complement of codimension two -/
theorem _root_.solution
    (A : Type) [hA : CommRing A] [hHensel : HenselianLocalRing A]
    [hNoeth : IsNoetherianRing A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    ∃ (c : THens A (maximalIdeal A) ≃+* Polynomial.henselianOrigin A)
      (e : AdicCompletion (Polynomial.henselianVariableIdeal A)
        (Polynomial.henselianOrigin A) ≃+* PowerSeries A),
      (∀ a : A, c (tBase A (maximalIdeal A) a) =
        algebraMap A (Polynomial.henselianOrigin A) a) ∧
      (∀ r : (Polynomial A), c (algebraMap (Polynomial A) (THens A (maximalIdeal A)) r) =
        algebraMap (Polynomial A) (Polynomial.henselianOrigin A) r) ∧
      (∀ (n : ℕ) (z : AdicCompletion (Polynomial.henselianVariableIdeal A)
          (Polynomial.henselianOrigin A)),
        Polynomial.henselianPowerQuotientEquiv A n
          (Polynomial.henselianCompletionEval A n z) =
        Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n)
          (PowerSeries.trunc n (e z))) ∧
      let f : THens A (maximalIdeal A) →+* PowerSeries A :=
        (e.toRingHom.comp (algebraMap (Polynomial.henselianOrigin A)
          (AdicCompletion (Polynomial.henselianVariableIdeal A)
            (Polynomial.henselianOrigin A)))).comp c.toRingHom
      let q : Spec (.of (THens A (maximalIdeal A))) ⟶ Spec (.of A) :=
        Spec.map (CommRingCat.ofHom (tBase A (maximalIdeal A)))
      let p : Spec (.of (PowerSeries A)) ⟶ Spec (.of (THens A (maximalIdeal A))) :=
        Spec.map (CommRingCat.ofHom f)
      f.Flat ∧ PrimeSpectrum.ComplementCodimAtLeastTwo (p ⁻¹ᵁ (q ⁻¹ᵁ V)) := by
  classical
  obtain ⟨c, hc, hpoly⟩ := pair_henselization_origin_equiv A
  obtain ⟨e, he, hinj, hflat⟩ := Polynomial.henselianOrigin_completion_powerSeries_flat A
  refine ⟨c, e, hc, hpoly, he, ?_⟩
  let B := THens A (maximalIdeal A)
  let f : B →+* PowerSeries A :=
    (e.toRingHom.comp (algebraMap (Polynomial.henselianOrigin A)
      (AdicCompletion (Polynomial.henselianVariableIdeal A)
        (Polynomial.henselianOrigin A)))).comp c.toRingHom
  have hcflat : c.toRingHom.Flat := RingHom.Flat.of_bijective c.bijective
  have hfflat : f.Flat := hcflat.comp hflat
  constructor
  · exact hfflat
  · let q : Spec (.of B) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (tBase A (maximalIdeal A)))
    let p : Spec (.of (PowerSeries A)) ⟶ Spec (.of B) :=
      Spec.map (CommRingCat.ofHom f)
    have hU : PrimeSpectrum.ComplementCodimAtLeastTwo (q ⁻¹ᵁ V) :=
      (tHenselization_preimage_complement_codimension_two A V hV).2
    let hAlg : Algebra B (PowerSeries A) := f.toAlgebra
    let hFlat : Module.Flat B (PowerSeries A) := by
      apply RingHom.flat_algebraMap_iff.mp
      exact hfflat
    let hGoingDown : Algebra.HasGoingDown B (PowerSeries A) := inferInstance
    intro z hz
    let w : PrimeSpectrum B := PrimeSpectrum.comap f z
    have hw : w ∉ (q ⁻¹ᵁ V) := by
      change PrimeSpectrum.comap f z ∉ (q ⁻¹ᵁ V) at hz
      exact hz
    have hwheight : 2 ≤ w.asIdeal.height := hU w hw
    have hzheight : w.asIdeal.height ≤ z.asIdeal.height := by
      exact height_comap_le_of_goingDown B (PowerSeries A) z
    exact hwheight.trans hzheight

end WeilConjectures.Etale
end

end
