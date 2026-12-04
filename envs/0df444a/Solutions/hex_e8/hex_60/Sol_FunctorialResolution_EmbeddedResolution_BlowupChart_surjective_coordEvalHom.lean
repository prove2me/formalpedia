-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.BlowupChart.surjective_coordEvalHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:39:05.830814+00:00
-- url     : https://prove2.me/submissions/8e1d1f86-77ba-4cbb-9606-d9c0e7fe12a4

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Theorems.hex_8a.hex_5b.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_coordEvalQuotientHom_mk
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_9d.hex_cc.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_C
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_ca.hex_92.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coord_def
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_fd.hex_91.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_def
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_dc.hex_a2.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord_of_mem
import Theorems.hex_c2.hex_c8.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord_of_notMem
import Theorems.hex_72.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord_self
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal


section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace BlowupChart
variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}
private theorem topIso_inv_appLE_apply {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y) (W : Y.Opens)
    (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (a : Γ(Y, W)) :
    V.topIso.inv.hom ((f.appLE W V hV).hom a)
      = ((f.resLE W V hV).appTop).hom (W.topIso.inv.hom a) := by
  have h := appLE_topIso_inv_comp f W V hV
  have h2 := congrArg (fun φ : Γ(Y, W) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom φ a) h
  rw [comp_hom_apply, comp_hom_apply] at h2
  exact h2
private theorem iso_inv_hom_apply {R T : CommRingCat.{u}} (e : R ≅ T) (x : R) :
    e.inv.hom (e.hom.hom x) = x := by
  have h := congrArg (fun φ : R ⟶ R => CommRingCat.Hom.hom φ x) e.hom_inv_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h
private theorem iso_hom_inv_apply {R T : CommRingCat.{u}} (e : R ≅ T) (x : T) :
    e.hom.hom (e.inv.hom x) = x := by
  have h := congrArg (fun φ : T ⟶ T => CommRingCat.Hom.hom φ x) e.inv_hom_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h
private theorem mvPolynomialIsoGlobalSectionsAffineSpace_hom_apply (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    (mvPolynomialIsoGlobalSectionsAffineSpace k m).hom.hom x = affineSpaceGlobalSectionsHom k m x := rfl
private theorem mvPolynomialIsoGlobalSectionsAffineSpace_hom_X (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u} (Fin m)) :
    (mvPolynomialIsoGlobalSectionsAffineSpace k m).hom.hom (MvPolynomial.X i)
      = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have hcancel : ∀ x : Γ(affineSpaceFin k m, ⊤),
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop).hom x) = x := by
    intro x
    exact iso_hom_inv_apply
      (Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op) x
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of k) i
  have h2 : (mvPolynomialIsoGlobalSectionsAffineSpace k m).hom.hom (MvPolynomial.X i)
      = ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv).hom
          (MvPolynomial.X i)) := rfl
  rw [h2, ← h, hcancel]
private theorem specIso_hom_comp_map_C (k : Type u) [Field k] (m : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) =
      affineSpaceFinToSpec k m := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv ≫
      affineSpaceFinToSpec k m =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]
private theorem mvPolynomialIsoGlobalSectionsAffineSpace_hom_C (k : Type u) [Field k] (m : ℕ) (a : k) :
    (mvPolynomialIsoGlobalSectionsAffineSpace k m).hom.hom (MvPolynomial.C a)
      = ((affineSpaceFinToSpec k m).appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom a) := by
  have h0 : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (affineSpaceFinToSpec k m).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : affineSpaceFin k m ⟶ Spec (CommRingCat.of k) =>
      (φ.appTop).hom z) (specIso_hom_comp_map_C k m)
  have key : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (affineSpaceFinToSpec k m).appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, h0]
  have e1 : (mvPolynomialIsoGlobalSectionsAffineSpace k m).hom.hom (MvPolynomial.C a)
      = ((CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
            (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom a := rfl
  rw [e1, key]
  rfl
private theorem affineSpaceFin_globalSections_hom_ext (k : Type u) [Field k] (m : ℕ) {T : CommRingCat.{u}}
    (u v : Γ(affineSpaceFin k m, ⊤) ⟶ T)
    (hτ : ∀ t : Γ(Spec (CommRingCat.of k), ⊤),
      u.hom (((affineSpaceFinToSpec k m).appTop).hom t)
        = v.hom (((affineSpaceFinToSpec k m).appTop).hom t))
    (hc : ∀ j : Fin m,
      u.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
        = v.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :
    u = v := by
  have key : ∀ w : MvPolynomial (ULift.{u} (Fin m)) k,
      u.hom ((mvPolynomialIsoGlobalSectionsAffineSpace k m).hom.hom w) = v.hom ((mvPolynomialIsoGlobalSectionsAffineSpace k m).hom.hom w) := by
    intro w
    refine MvPolynomial.induction_on
      (motive := fun z : MvPolynomial (ULift.{u} (Fin m)) k =>
        u.hom ((mvPolynomialIsoGlobalSectionsAffineSpace k m).hom.hom z) = v.hom ((mvPolynomialIsoGlobalSectionsAffineSpace k m).hom.hom z))
      w (fun a => ?_) (fun q r hq hr => ?_) (fun q i hq => ?_)
    · rw [mvPolynomialIsoGlobalSectionsAffineSpace_hom_C]
      exact hτ _
    · simp only [map_add]
      rw [hq, hr]
    · obtain ⟨j⟩ := i
      simp only [map_mul]
      rw [hq, mvPolynomialIsoGlobalSectionsAffineSpace_hom_X, hc j]
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  have h := key ((mvPolynomialIsoGlobalSectionsAffineSpace k m).inv.hom z)
  rwa [iso_hom_inv_apply] at h
private theorem coordBlowupSubstMap_appTop_affineSpaceFinToSpec (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    ((coordBlowupSubstMap k m S s).appTop).hom (((affineSpaceFinToSpec k m).appTop).hom t)
      = ((affineSpaceFinToSpec k m).appTop).hom t := by
  have h : ((coordBlowupSubstMap k m S s ≫ affineSpaceFinToSpec k m).appTop).hom t
      = ((affineSpaceFinToSpec k m).appTop).hom t :=
    congrArg (fun φ : affineSpaceFin k m ⟶ Spec (CommRingCat.of k) => (φ.appTop).hom t)
      (coordBlowupSubstMap_comp_affineSpaceFinToSpec k m S s)
  rw [comp_appTop_apply] at h
  exact h
private theorem chart_appTop_coordBlowupSubstMap_apply (B : BlowupChart π c S s) (z : Γ(affineSpaceFin k m, ⊤)) :
    (B.chart.map.appTop).hom (((coordBlowupSubstMap k m S s).appTop).hom z)
      = ((π.resLE U B.domain B.domain_le).appTop).hom ((c.map.appTop).hom z) := by
  have h : ((B.chart.map ≫ coordBlowupSubstMap k m S s).appTop).hom z
      = ((π.resLE U B.domain B.domain_le ≫ c.map).appTop).hom z :=
    congrArg (fun φ : B.domain.toScheme ⟶ affineSpaceFin k m => (φ.appTop).hom z) B.comm
  rw [comp_appTop_apply, comp_appTop_apply] at h
  exact h
private theorem etaleChart_appTop_affineSpaceFinToSpec_apply {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}
    {W : Y.Opens} (d : EtaleChart q W m) (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    W.topIso.hom.hom ((d.map.appTop).hom (((affineSpaceFinToSpec k m).appTop).hom t))
      = sectionsAlgebraMap k q W (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
  have ha : affineSpaceGlobalSectionsHom k m
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((affineSpaceFinToSpec k m).appTop).hom t := by
    rw [← mvPolynomialIsoGlobalSectionsAffineSpace_hom_apply k m, mvPolynomialIsoGlobalSectionsAffineSpace_hom_C, iso_inv_hom_apply]
  rw [← ha]
  exact EtaleChart.coordRingHom_C d _
private theorem constToCoordRelationQuotient_apply (B : BlowupChart π c S s) (y : Γ(X, U)) :
    constToCoordRelationQuotient B y = Ideal.Quotient.mk (Ideal.span (Set.range B.coordRelation)) (MvPolynomial.C y) := rfl
private theorem coordEvalQuotientHom_constToCoordRelationQuotient (B : BlowupChart π c S s) (y : Γ(X, U)) :
    B.coordEvalQuotientHom (constToCoordRelationQuotient B y) = (π.appLE U B.domain B.domain_le).hom y := by
  rw [constToCoordRelationQuotient_apply, coordEvalQuotientHom_mk, coordEvalHom_C]
private theorem openSectionsToCoordRelationQuotient_apply (B : BlowupChart π c S s) (y : Γ(U.toScheme, ⊤)) :
    (openSectionsToCoordRelationQuotient B).hom y
      = Ideal.Quotient.mk (Ideal.span (Set.range B.coordRelation))
        (MvPolynomial.C (U.topIso.hom.hom y)) := rfl
private theorem affineSectionsToCoordRelationQuotient_coord (B : BlowupChart π c S s) (j : Fin m) :
    (affineSectionsToCoordRelationQuotient B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.coordRelation))
        (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) := by
  have h : (mvPolynomialIsoGlobalSectionsAffineSpace k m).inv.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) := by
    rw [← mvPolynomialIsoGlobalSectionsAffineSpace_hom_X k m (ULift.up j : ULift.{u} (Fin m)), iso_inv_hom_apply]
  have h2 : (affineSectionsToCoordRelationQuotient B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = (MvPolynomial.eval₂Hom ((constToCoordRelationQuotient B).comp (sectionsAlgebraMap k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.coordRelation)) (MvPolynomial.X i)))
        ((mvPolynomialIsoGlobalSectionsAffineSpace k m).inv.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_X']
private theorem affineSectionsToCoordRelationQuotient_affineSpaceFinToSpec (B : BlowupChart π c S s)
    (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    (affineSectionsToCoordRelationQuotient B).hom (((affineSpaceFinToSpec k m).appTop).hom t)
      = constToCoordRelationQuotient B (sectionsAlgebraMap k p U
          (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t)) := by
  have ha : (mvPolynomialIsoGlobalSectionsAffineSpace k m).hom.hom
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((affineSpaceFinToSpec k m).appTop).hom t := by
    rw [mvPolynomialIsoGlobalSectionsAffineSpace_hom_C, iso_inv_hom_apply]
  have h : (mvPolynomialIsoGlobalSectionsAffineSpace k m).inv.hom (((affineSpaceFinToSpec k m).appTop).hom t)
      = MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
    rw [← ha, iso_inv_hom_apply]
  have h2 : (affineSectionsToCoordRelationQuotient B).hom (((affineSpaceFinToSpec k m).appTop).hom t)
      = (MvPolynomial.eval₂Hom ((constToCoordRelationQuotient B).comp (sectionsAlgebraMap k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.coordRelation)) (MvPolynomial.X i)))
        ((mvPolynomialIsoGlobalSectionsAffineSpace k m).inv.hom (((affineSpaceFinToSpec k m).appTop).hom t)) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_C]
  rfl
private theorem openSectionsToCoordRelationQuotient_coord (B : BlowupChart π c S s) (j : Fin m) :
    (openSectionsToCoordRelationQuotient B).hom
        ((c.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.coordRelation))
        (MvPolynomial.C (c.coord j)) := by
  rw [openSectionsToCoordRelationQuotient_apply, ← EtaleChart.coord_def c j]
private theorem mk_eq_mk_C_coord (B : BlowupChart π c S s) (j : Fin m) :
    Ideal.Quotient.mk (Ideal.span (Set.range B.coordRelation))
        ((if j ∈ S ∧ j ≠ s then
            MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) *
              MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
          else MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) :
            MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.coordRelation))
        (MvPolynomial.C (c.coord j)) := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range B.coordRelation)) (B.coordRelation j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  rw [coordRelation_def, map_sub, sub_eq_zero] at h
  exact h
private theorem appTop_comp_affineSectionsToCoordRelationQuotient (B : BlowupChart π c S s) :
    (coordBlowupSubstMap k m S s).appTop ≫ affineSectionsToCoordRelationQuotient B = c.map.appTop ≫ openSectionsToCoordRelationQuotient B := by
  refine affineSpaceFin_globalSections_hom_ext k m _ _ (fun t => ?_) (fun j => ?_)
  · rw [comp_hom_apply, comp_hom_apply, coordBlowupSubstMap_appTop_affineSpaceFinToSpec,
      affineSectionsToCoordRelationQuotient_affineSpaceFinToSpec, openSectionsToCoordRelationQuotient_apply, etaleChart_appTop_affineSpaceFinToSpec_apply c t]
    rfl
  · rw [comp_hom_apply, comp_hom_apply, openSectionsToCoordRelationQuotient_coord]
    by_cases hjS : j ∈ S
    · by_cases hjs : j = s
      · subst hjs
        rw [coordBlowupSubstMap_appTop_coord_self, affineSectionsToCoordRelationQuotient_coord]
        have hrel := mk_eq_mk_C_coord B j
        rw [if_neg (by simp)] at hrel
        exact hrel
      · rw [coordBlowupSubstMap_appTop_coord_of_mem k m S s j hjS hjs, map_mul, affineSectionsToCoordRelationQuotient_coord,
          affineSectionsToCoordRelationQuotient_coord, ← map_mul]
        have hrel := mk_eq_mk_C_coord B j
        rw [if_pos ⟨hjS, hjs⟩] at hrel
        exact hrel
    · rw [coordBlowupSubstMap_appTop_coord_of_notMem k m S s j hjS, affineSectionsToCoordRelationQuotient_coord]
      have hrel := mk_eq_mk_C_coord B j
      rw [if_neg (by tauto)] at hrel
      exact hrel
private theorem bijective_coordEvalQuotientHom_of_isPullback (B : BlowupChart π c S s)
    (hU : IsAffineOpen U)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (coordBlowupSubstMap k m S s) c.map) :
    Function.Bijective B.coordEvalQuotientHom := by
  have hUaff : IsAffine U.toScheme := hU
  have hPaff : IsAffine (CategoryTheory.Limits.pullback (coordBlowupSubstMap k m S s) c.map) :=
    inferInstance
  have hDaff : IsAffine B.domain.toScheme := IsAffine.of_isIso hB.isoPullback.hom
  have HP : IsPushout (coordBlowupSubstMap k m S s).appTop c.map.appTop B.chart.map.appTop
      (π.resLE U B.domain B.domain_le).appTop :=
    AlgebraicGeometry.isPushout_appTop_of_isPullback hB
  obtain ⟨Δ, hinl, hinr⟩ :
      ∃ Δ : Γ(B.domain.toScheme, ⊤) ⟶
          CommRingCat.of
            (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.coordRelation)),
        B.chart.map.appTop ≫ Δ = affineSectionsToCoordRelationQuotient B ∧
          (π.resLE U B.domain B.domain_le).appTop ≫ Δ = openSectionsToCoordRelationQuotient B :=
    ⟨HP.desc (affineSectionsToCoordRelationQuotient B) (openSectionsToCoordRelationQuotient B) (appTop_comp_affineSectionsToCoordRelationQuotient B),
      HP.inl_desc _ _ _, HP.inr_desc _ _ _⟩
  have hinl' : ∀ z, Δ.hom ((B.chart.map.appTop).hom z) = (affineSectionsToCoordRelationQuotient B).hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) hinl
    rw [comp_hom_apply] at h
    exact h
  have hinr' : ∀ y, Δ.hom (((π.resLE U B.domain B.domain_le).appTop).hom y)
      = (openSectionsToCoordRelationQuotient B).hom y := by
    intro y
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ y) hinr
    rw [comp_hom_apply] at h
    exact h
  have hbeta : Δ ≫ CommRingCat.ofHom B.coordEvalQuotientHom = B.domain.topIso.hom := by
    refine HP.hom_ext ?_ ?_
    · rw [← Category.assoc, hinl]
      refine affineSpaceFin_globalSections_hom_ext k m _ _ (fun t => ?_) (fun j => ?_)
      · rw [comp_hom_apply, comp_hom_apply, affineSectionsToCoordRelationQuotient_affineSpaceFinToSpec,
          ← etaleChart_appTop_affineSpaceFinToSpec_apply c t, CommRingCat.hom_ofHom, coordEvalQuotientHom_constToCoordRelationQuotient,
          appLE_topIso_hom_apply π U B.domain B.domain_le,
          ← chart_appTop_coordBlowupSubstMap_apply B (((affineSpaceFinToSpec k m).appTop).hom t),
          coordBlowupSubstMap_appTop_affineSpaceFinToSpec]
      · rw [comp_hom_apply, comp_hom_apply, affineSectionsToCoordRelationQuotient_coord,
          CommRingCat.hom_ofHom, coordEvalQuotientHom_mk, coordEvalHom_X, EtaleChart.coord_def B.chart j]
    · rw [← Category.assoc, hinr]
      refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
      rw [comp_hom_apply, comp_hom_apply, CommRingCat.hom_ofHom,
        openSectionsToCoordRelationQuotient_apply, coordEvalQuotientHom_mk, coordEvalHom_C,
        appLE_topIso_hom_apply π U B.domain B.domain_le]
  have hbeta' : ∀ z, B.coordEvalQuotientHom (Δ.hom z) = B.domain.topIso.hom.hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) hbeta
    rw [comp_hom_apply] at h
    exact h
  have hring : (Δ.hom).comp ((B.domain.topIso.inv.hom).comp B.coordEvalQuotientHom)
      = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext ?_
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [coordEvalQuotientHom_mk, coordEvalHom_C, topIso_inv_appLE_apply, hinr', openSectionsToCoordRelationQuotient_apply,
        iso_hom_inv_apply]
    · obtain ⟨j⟩ := i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [coordEvalQuotientHom_mk, coordEvalHom_X, EtaleChart.coord_def B.chart j, iso_inv_hom_apply,
        hinl', affineSectionsToCoordRelationQuotient_coord]
  have halpha : ∀ q, Δ.hom (B.domain.topIso.inv.hom (B.coordEvalQuotientHom q)) = q := by
    intro q
    have h := RingHom.congr_fun hring q
    simpa only [RingHom.comp_apply, RingHom.id_apply] using h
  refine ⟨fun x y hxy => ?_, fun y => ⟨Δ.hom (B.domain.topIso.inv.hom y), ?_⟩⟩
  · rw [← halpha x, ← halpha y, hxy]
  · rw [hbeta', iso_hom_inv_apply]
end BlowupChart
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.BlowupChart
variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}
namespace FunctorialResolution.EmbeddedResolution.BlowupChart
theorem _root_.solution (B : BlowupChart π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (coordBlowupSubstMap k m S s) c.map) :
    Function.Surjective B.coordEvalHom := by
  intro y
  obtain ⟨q, hq⟩ := (bijective_coordEvalQuotientHom_of_isPullback B hU hB).2 y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a, hq⟩
end FunctorialResolution.EmbeddedResolution.BlowupChart
