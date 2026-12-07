-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentHigher_zero_qfTraceConst_dominated
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T21:20:16.221262+00:00
-- url     : https://prove2.me/submissions/3ff58557-7986-458d-9c7d-59cca7f59610

import Mathlib
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_PoincareDuality_TraceFKSingleZeroCoefficientTransport
import Definitions.hex_f5.hex_e3.Def_WeilConjectures_Etale_ShriekHigherOHeavy
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Theorems.hex_01.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativePushMap_const
import Theorems.hex_20.hex_2f.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativeTrace_eq
import Theorems.hex_4b.hex_bf.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactSingle_resolution_fac
import Theorems.hex_77.hex_23.Thm_WeilConjectures_Etale_dominatedExchange_const
import Theorems.hex_dd.hex_dd.Thm_WeilConjectures_Etale_lerayDominatedNatIso_finite_degreeZero
import Theorems.hex_70.hex_c0.Thm_WeilConjectures_Etale_lerayIndependentNatIso_eq_dominated

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentHigher_zero_qfTraceConst_dominated`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.TraceFormula.Proj (plusQIso extendMapG extendMapG_f)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem zeroReadback_single_quotient_fac
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] (X : B) :
    let HD := DerivedCategory.homologyFunctor B 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0) HD ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    c.inv.app X ≫ HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app
        ((CochainComplex.singleFunctor B 0).obj X) =
      (singleObjHomologySelfIso (.up ℤ) 0 X).inv := by
  intro HD c
  have hs :
      (((SingleFunctors.evaluation B (DerivedCategory B) 0).mapIso
        (DerivedCategory.singleFunctorsPostcompQIso B)).hom.app X) = 𝟙 _ := by
    exact NatTrans.congr_app (DerivedCategory.singleFunctorsPostcompQIso_hom_hom B 0) X
  have hc : c.hom.app X =
      HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫
        (DerivedCategory.homologyFunctorFactors B 0).hom.app
          ((CochainComplex.singleFunctor B 0).obj X) ≫
        (singleObjHomologySelfIso (.up ℤ) 0 X).hom := by
    simp only [c, DerivedCategory.Plus.singleFunctorιIso,
      DerivedCategory.singleFunctorCompHomologyFunctorIso, Iso.trans_hom,
      NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, hs, Iso.refl_hom, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      DerivedCategory.singleFunctorIsoCompQ, HomologicalComplex.homologyFunctorSingleIso,
      NatIso.ofComponents_hom_app]
    repeat' first | erw [CategoryTheory.Functor.map_id] | erw [Category.id_comp] |
      erw [Category.comp_id]
    all_goals rfl
  apply (cancel_mono (singleObjHomologySelfIso (.up ℤ) 0 X).hom).mp
  calc
    _ = c.inv.app X ≫ c.hom.app X := by
      erw [hc]
      try simp only [Category.assoc]
      all_goals rfl
    _ = 𝟙 _ := c.inv_hom_id_app X
    _ = _ := (singleObjHomologySelfIso (.up ℤ) 0 X).inv_hom_id.symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.TraceFormula.Proj (plusQIso extendMapG extendMapG_f)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem zeroReadback_resolution_augmentation
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {X : B} (R : InjectiveResolution X) :
    let H := DerivedCategory.Plus.homologyFunctor B 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0)
      (DerivedCategory.homologyFunctor B 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    c.inv.app X ≫ H.map (toResolutionPlus R) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus R) ≫
      (extendReadNatIsoReadback B 0).hom.app R.cocomplex =
    (singleObjHomologySelfIso (.up ℕ) 0 X).inv ≫ homologyMap R.ι 0 := by
  intro H c
  let HD := DerivedCategory.homologyFunctor B 0
  let LN : CochainComplex B ℕ := R.cocomplex
  let LZ : CochainComplex B ℤ := R.cochainComplex
  let SZ : CochainComplex B ℤ := (CochainComplex.singleFunctor B 0).obj X
  let SN : CochainComplex B ℕ := (single B (.up ℕ) 0).obj X
  let LR : CochainComplex.Plus B := resolutionPlus R
  let qR : DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj LR) ≅
      DerivedCategory.Q.obj LZ := plusQIso LR
  have hι : DerivedCategory.Plus.ι.map (toResolutionPlus R) =
      (DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X ≫
        DerivedCategory.Q.map R.ι' ≫ qR.inv := by
    unfold toResolutionPlus
    exact DerivedCategory.Plus.ι.map_preimage _
  have hb : (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus R) =
      HD.map qR.hom ≫ (DerivedCategory.homologyFunctorFactors B 0).hom.app LZ := by
    change (𝟙 _ ≫ HD.map qR.hom ≫ 𝟙 _ ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app LZ) = _
    simp only [Category.id_comp, Category.comp_id]
  have hn := (DerivedCategory.homologyFunctorFactors B 0).hom.naturality R.ι'
  change HD.map (DerivedCategory.Q.map R.ι') ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app LZ =
    (DerivedCategory.homologyFunctorFactors B 0).hom.app SZ ≫ homologyMap R.ι' 0 at hn
  have hq : H.map (toResolutionPlus R) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus R) =
      HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫
        (DerivedCategory.homologyFunctorFactors B 0).hom.app SZ ≫ homologyMap R.ι' 0 := by
    change HD.map (DerivedCategory.Plus.ι.map (toResolutionPlus R)) ≫ _ = _
    rw [hb, hι]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
    exact congrArg (HD.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app X) ≫ ·) hn
  have hz : (singleObjHomologySelfIso (.up ℤ) 0 X).inv ≫ homologyMap R.ι' 0 ≫
        (LN.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := (0 : ℤ)) rfl).hom =
      (singleObjHomologySelfIso (.up ℕ) 0 X).inv ≫ homologyMap R.ι 0 := by
    let m : LN.homology 0 ⟶ LN.X 0 :=
      (CochainComplex.isoHomologyπ₀ LN).inv ≫ LN.iCycles 0
    apply (cancel_mono m).mp
    have hN : (singleObjHomologySelfIso (.up ℕ) 0 X).inv ≫ homologyMap R.ι 0 ≫ m =
        (singleObjXSelf (.up ℕ) 0 X).inv ≫ R.ι.f 0 := by
      dsimp only [m]
      rw [CochainComplex.isoHomologyπ₀_inv_naturality_assoc]
      rw [← singleObjCyclesSelfIso_inv_homologyπ]
      simp only [Category.assoc, isoHomologyπ_hom_inv_id_assoc]
      erw [cyclesMap_i, singleObjCyclesSelfIso_inv_iCycles_assoc]
    simp only [Category.assoc]
    rw [hN]
    dsimp only [m]
    rw [← singleObjCyclesSelfIso_inv_homologyπ]
    simp only [Category.assoc]
    rw [homologyπ_naturality_assoc]
    erw [homologyπ_extendHomologyIso_hom_assoc]
    erw [isoHomologyπ_hom_inv_id_assoc]
    erw [extendCyclesIso_hom_iCycles, cyclesMap_i_assoc,
      singleObjCyclesSelfIso_inv_iCycles_assoc, R.ι'_f_zero]
    dsimp only [LN, LZ]
    simp only [InjectiveResolution.cochainComplexXIso, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      CochainComplex.single₀ObjXSelf, Iso.refl_inv, Category.id_comp]
    exact (Category.id_comp (R.ι.f 0)).symm
  calc
    _ = (singleObjHomologySelfIso (.up ℤ) 0 X).inv ≫ homologyMap R.ι' 0 ≫
        (LN.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := (0 : ℤ)) rfl).hom := by
      rw [reassoc_of% hq, reassoc_of% (zeroReadback_single_quotient_fac X)]
      rfl
    _ = _ := hz

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.TraceFormula.Proj (extendMapG extendMapG_f)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso mapExtendIso mapExtendComponent)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem zeroReadback_mapped_resolution_tail
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] {X : A} (R : InjectiveResolution X) :
    let J := exactMappedInjectiveResolution F R
    let d : resolutionPlus J ≅ F.mapCochainComplexPlus.obj (resolutionPlus R) :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F R)
    let H := DerivedCategory.Plus.homologyFunctor B 0
    H.map (DerivedCategory.Plus.Q.map d.hom) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app
        (F.mapCochainComplexPlus.obj (resolutionPlus R)) ≫
      (pushHomologyExtendNatIsoReadback F 0).hom.app R.cocomplex =
    (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus J) ≫
      (extendReadNatIsoReadback B 0).hom.app J.cocomplex := by
  intro J d H
  let N : CochainComplex B ℕ :=
    (F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let K : CochainComplex B ℤ := N.extend ComplexShape.embeddingUpNat
  let L : CochainComplex B ℤ :=
    (F.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex
  let a : K ⟶ L := d.hom.hom
  let b : L ⟶ K := (extendPushNatIso F).hom.app R.cocomplex
  let u : K ⟶ K := a ≫ b
  let e₀ : L.X 0 ≅ K.X 0 := mapExtendComponent F R.cocomplex (.ofNat 0)
  have hu₀ : u.f 0 = 𝟙 (K.X 0) := by
    change (mapExtendIso F R.cocomplex).inv.f 0 ≫
      (extendMapG F ComplexShape.embeddingUpNat
        (𝟙 ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex))).f 0 = 𝟙 (K.X 0)
    erw [extendMapG_f F ComplexShape.embeddingUpNat _ (i := 0) rfl]
    erw [HomologicalComplex.id_f, Category.id_comp]
    change e₀.inv ≫ e₀.hom = 𝟙 (K.X 0)
    exact e₀.inv_hom_id
  have huC : cyclesMap u 0 = 𝟙 (K.cycles 0) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [cyclesMap_i, hu₀, Category.comp_id, Category.id_comp]
  have huH : homologyMap u 0 = 𝟙 (K.homology 0) := by
    apply (cancel_epi (K.homologyπ 0)).mp
    rw [homologyπ_naturality, huC, Category.id_comp, Category.comp_id]
  have hH : homologyMap a 0 ≫ homologyMap b 0 = 𝟙 (K.homology 0) := by
    rw [← homologyMap_comp]
    exact huH
  have hn := (cochainPlusHomologyNatIsoReadback B 0).hom.naturality d.hom
  change H.map (DerivedCategory.Plus.Q.map d.hom) ≫
      (cochainPlusHomologyNatIsoReadback B 0).hom.app
        (F.mapCochainComplexPlus.obj (resolutionPlus R)) =
    (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus J) ≫
      homologyMap a 0 at hn
  have hp : (pushHomologyExtendNatIsoReadback F 0).hom.app R.cocomplex =
      homologyMap b 0 ≫ (extendReadNatIsoReadback B 0).hom.app J.cocomplex := by
    change (𝟙 _ ≫ homologyMap b 0 ≫ 𝟙 _ ≫
      (extendReadNatIsoReadback B 0).hom.app N) = _
    simp only [Category.id_comp, Category.comp_id] <;> rfl
  rw [reassoc_of% hn, hp]
  rw [reassoc_of% hH]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.PoincareDuality.TraceFK

theorem rightDerivedZero_augmentation_homology
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] {X : A} (R : InjectiveResolution X) :
    let a := (singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app X ≫
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι
    (singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (F.obj X)).inv ≫
      homologyMap a 0 =
    R.toRightDerivedZero' F ≫
      (CochainComplex.isoHomologyπ₀
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex)).hom := by
  intro a
  let S := (single B (ComplexShape.up ℕ) 0).obj (F.obj X)
  let M := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  apply (cancel_mono (CochainComplex.isoHomologyπ₀ M).inv).mp
  rw [Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality]
  rw [← singleObjCyclesSelfIso_inv_homologyπ]
  change ((singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 (F.obj X)).inv ≫
      (CochainComplex.isoHomologyπ₀ S).hom) ≫
        ((CochainComplex.isoHomologyπ₀ S).inv ≫ cyclesMap a 0) =
    (R.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ M).hom) ≫
      (CochainComplex.isoHomologyπ₀ M).inv
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_mono (M.iCycles 0)).mp
  rw [Category.assoc, cyclesMap_i, R.toRightDerivedZero'_comp_iCycles F]
  erw [← Category.assoc, singleObjCyclesSelfIso_inv_iCycles]
  have hcoeff := singleZero_coefficient_transport F X (Y := M.X 0) (F.map (R.ι.f 0))
  set_option backward.isDefEq.respectTransparency false in
    simpa only [a, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      Category.assoc] using hcoeff

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open HomologicalComplex
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem derivedPushReadbackIso_zero_exact_fac
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] {X : A} (R : InjectiveResolution X) :
    let H := DerivedCategory.Plus.homologyFunctor B 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0)
      (DerivedCategory.homologyFunctor B 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    (derivedPushReadbackIso F R 0).hom =
      H.map ((rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
        (exactPlusSingleNatIso F 0).hom.app X) ≫ c.hom.app (F.obj X) ≫
      R.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex)).hom := by
  intro H c
  let J := exactMappedInjectiveResolution F R
  let d : resolutionPlus J ≅ F.mapCochainComplexPlus.obj (resolutionPlus R) :=
    ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F R)
  let a := (rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
    (exactPlusSingleNatIso F 0).hom.app X
  let bJ : H.obj (DerivedCategory.Plus.Q.obj (resolutionPlus J)) ⟶
      J.cochainComplex.homology 0 :=
    (cochainPlusHomologyNatIsoReadback B 0).hom.app (resolutionPlus J)
  let eJ : J.cochainComplex.homology 0 ⟶ J.cocomplex.homology 0 :=
    (extendReadNatIsoReadback B 0).hom.app J.cocomplex
  have ha := rightDerivedExactSingle_resolution_fac F R
  have hD : (derivedPushReadbackIso F R 0).hom =
      H.map (derivedPushResolutionIso F R).hom ≫
        (cochainPlusHomologyNatIsoReadback B 0).hom.app
          (F.mapCochainComplexPlus.obj (resolutionPlus R)) ≫
        (pushHomologyExtendNatIsoReadback F 0).hom.app R.cocomplex := rfl
  have haH : H.map (derivedPushResolutionIso F R).hom =
      H.map a ≫ H.map (toResolutionPlus J) ≫ H.map (DerivedCategory.Plus.Q.map d.hom) := by
    have hh := congrArg H.map ha
    simpa only [a, J, d, CategoryTheory.Functor.map_comp, Category.assoc] using hh.symm
  have ht := zeroReadback_mapped_resolution_tail F R
  have hJ : c.inv.app (F.obj X) ≫ H.map (toResolutionPlus J) ≫ bJ ≫ eJ =
      (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 :=
    zeroReadback_resolution_augmentation J
  have hJN : H.map (toResolutionPlus J) ≫ bJ ≫ eJ =
      c.hom.app (F.obj X) ≫
        (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 := by
    have hh := congrArg (c.hom.app (F.obj X) ≫ ·) hJ
    simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using hh
  have hN : (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 =
      R.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex)).hom := by
    simpa only [J, exactMappedInjectiveResolution] using
      (rightDerivedZero_augmentation_homology F R)
  calc
    _ = H.map a ≫ H.map (toResolutionPlus J) ≫ bJ ≫ eJ := by
      rw [hD, haH]
      simp only [Category.assoc]
      rw [ht]
    _ = H.map a ≫ c.hom.app (F.obj X) ≫
        (singleObjHomologySelfIso (.up ℕ) 0 (F.obj X)).inv ≫ homologyMap J.ι 0 := by
      rw [hJN]
    _ = _ := congrArg (fun v => H.map a ≫ c.hom.app (F.obj X) ≫ v) hN

theorem rightDerivedPlusReadNatIso_zero_exact
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] (X : A) :
    let H := DerivedCategory.Plus.homologyFunctor B 0
    let S := DerivedCategory.Plus.singleFunctor A 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso B 0)
      (DerivedCategory.homologyFunctor B 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
    H.map ((rightDerivedExactNatIso F).hom.app (S.obj X) ≫
      (exactPlusSingleNatIso F 0).hom.app X) ≫ c.hom.app (F.obj X) =
      (rightDerivedPlusReadNatIso F 0).hom.app X ≫
        F.rightDerivedZeroIsoSelf.hom.app X := by
  intro H S c
  let R := injectiveResolution X
  let a := H.map ((rightDerivedExactNatIso F).hom.app (S.obj X) ≫
    (exactPlusSingleNatIso F 0).hom.app X) ≫ c.hom.app (F.obj X)
  have hframe := derivedPushReadbackIso_zero_exact_fac F R
  have hunit := R.toRightDerivedZero_eq F
  change a = ((derivedPushReadbackIso F R 0).hom ≫ (R.isoRightDerivedObj F 0).inv) ≫
    F.rightDerivedZeroIsoSelf.hom.app X
  rw [hframe]
  symm
  calc
    _ = a ≫ (R.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex)).hom ≫
        (R.isoRightDerivedObj F 0).inv) ≫ F.rightDerivedZeroIsoSelf.hom.app X := by
      simp only [a, H, S, c, Category.assoc]
    _ = a ≫ F.toRightDerivedZero.app X ≫ F.rightDerivedZeroIsoSelf.hom.app X := by
      rw [← hunit]
    _ = a := by
      exact (congrArg (a ≫ ·) (F.rightDerivedZeroIsoSelf_inv_hom_id_app X)).trans
        (Category.comp_id a)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram lerayIndependentNatIso shriekHigherNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

theorem lerayIndependentHigher_hom_app {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D : Type} [Category D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0)) (n : ℕ)
    (x : D) :
    (lerayIndependentHigher w j p k q hp hq h G hG n).hom.app x =
      (shriekHigherNatIso j p n).inv.app (G.obj x) ≫
        (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((lerayIndependentNatIso w j p k q hp hq h
            (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0) hG).hom.app x) ≫
        (shriekHigherNatIso k q n).hom.app (G.obj x) := by
  have e : (lerayIndependentHigher w j p k q hp hq h G hG n).hom.app x =
      (shriekHigherO j p n).inv.app (G.obj x) ≫
        (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((lerayIndependentO w j p k q hp hq h
            (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0) hG).hom.app x) ≫
        (shriekHigherO k q n).hom.app (G.obj x) := rfl
  rw [e, shriekHigherO_def, shriekHigherO_def, lerayIndependentO_def]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "PF" => smallEtalePushforward

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance ratDShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

private lemma tr_abs {𝒞 : Type*} [Category* 𝒞] {G₀ D₀ G D Z : 𝒞} (μ : G₀ ⟶ G) (a' : G₀ ≅ D₀) (e : G ≅ D)
    (s : D₀ ⟶ D) (t : G ⟶ Z) (t' : G₀ ⟶ Z) (h₁ : μ ≫ e.hom = a'.hom ≫ s) (h₂ : μ ≫ t = t') :
    a'.inv ≫ t' = s ≫ e.inv ≫ t := by
  have hμ : μ = a'.hom ≫ s ≫ e.inv := by
    rw [← Category.assoc, ← h₁, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [← h₂, hμ]
  simp

set_option backward.isDefEq.respectTransparency.types false in
private lemma tr_const {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q) [IsOpenImmersion j] [IsOpenImmersion j']
    {r : P ⟶ Q} (h : IsPullback j (𝟙 U) r j') (p : Q ⟶ Y) [IsFinite p] [IsFinite r] [IsFinite (r ≫ p)]
    [Flat (j ≫ (r ≫ p))] [LocallyOfFinitePresentation (j ≫ (r ≫ p))]
    [Flat (j' ≫ p)] [LocallyOfFinitePresentation (j' ≫ p)] (A : Ab.{1}) :
    (PF p).map ((shriek j').map ((smallEtalePullbackConstantIso (j' ≫ p)).inv.app A)) ≫
        (supportedTrace j' p).app ((Const Y).obj A) =
      ((PF p).map (dominatedExchange j r j' h ((Const U).obj A)) ≫
        (smallEtalePushforwardComp r p).hom.app ((shriek j).obj ((Const U).obj A))) ≫
        (PF (r ≫ p)).map ((shriek j).map ((smallEtalePullbackConstantIso (j ≫ (r ≫ p))).inv.app A)) ≫
        (supportedTrace j (r ≫ p)).app ((Const Y).obj A) := by
  have h₁ := refinementRelativePushMap_const j j' h.flip p A
  have h₂ := refinementRelativeTrace_eq j j' h.flip p (const Y A)
  rw [dominatedExchange_const j r j' h A]
  exact tr_abs _ ((PF p).mapIso ((shriek j').mapIso (constIso (j' ≫ p) A)))
    ((PF (r ≫ p)).mapIso ((shriek j).mapIso (constIso (j ≫ (r ≫ p)) A))) _ _ _ h₁ h₂

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private noncomputable def rdqfE {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] :
    smallEtalePullback (j ≫ p) ⋙ RfShriek.higher j p 0 ⟶ 𝟭 _ :=
  (Functor.whiskerLeft (smallEtalePullback (j ≫ p))
      (Functor.whiskerLeft (shriek j) (higherDirectImageZeroIso p).hom)) ≫
    (Functor.associator _ _ _).inv ≫ supportedTrace j p

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private noncomputable def rdqfcE {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] :
    Const W ⋙ RfShriek.higher j p 0 ⟶ Const T :=
  (Functor.isoWhiskerRight (smallEtalePullbackConstantIso (j ≫ p)).symm (RfShriek.higher j p 0)).hom ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (Const T) (rdqfE j p) ≫
    (Functor.rightUnitor _).hom

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem rd_qfE_eq {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] :
    qfTrace (⟨P, j, p, rfl⟩ : Model (j ≫ p)) = rdqfE j p := by
  unfold qfTrace
  rw [eqToHom_refl, Functor.whiskerRight_id', Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem rd_qfcE_eq {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] :
    qfTraceConst (⟨P, j, p, rfl⟩ : Model (j ≫ p)) = rdqfcE j p := by
  unfold qfTraceConst
  rw [rd_qfE_eq]
  rfl

private lemma app_abs {𝒜 𝒳 𝒴 : Type*} [Category* 𝒜] [Category* 𝒳] [Category* 𝒴] (Cx : 𝒜 ⥤ 𝒳) (Cy : 𝒜 ⥤ 𝒴)
    (PB : 𝒴 ⥤ 𝒳) (H : 𝒳 ⥤ 𝒴) (iso : Cy ⋙ PB ≅ Cx) (Q : PB ⋙ H ⟶ 𝟭 𝒴) (L : 𝒜) :
    ((Functor.isoWhiskerRight iso.symm H).hom ≫ (Functor.associator Cy PB H).hom ≫
        Functor.whiskerLeft Cy Q ≫ (Functor.rightUnitor Cy).hom).app L =
      H.map (iso.inv.app L) ≫ Q.app (Cy.obj L) := by
  simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem rd_qfcE_app {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (L : Ab.{1}) :
    (rdqfcE j p).app L = (RfShriek.higher j p 0).map ((smallEtalePullbackConstantIso (j ≫ p)).inv.app L) ≫
      (rdqfE j p).app ((Const T).obj L) :=
  app_abs (Const W) (Const T) (smallEtalePullback (j ≫ p)) (RfShriek.higher j p 0)
    (smallEtalePullbackConstantIso (j ≫ p)) (rdqfE j p) L

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem rd_qfE_app {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (G : SmallEtaleAbelianSheaf T) :
    (rdqfE j p).app G =
      (higherDirectImageZeroIso p).hom.app ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj G)) ≫
        (supportedTrace j p).app G := by
  simp [rdqfE]

private lemma core_abs {𝒜b 𝒳 𝒬 𝒰 𝒴 : Type*} [Category* 𝒜b] [Category* 𝒳] [Category* 𝒬] [Category* 𝒰]
    [Category* 𝒴] (Cx : 𝒜b ⥤ 𝒳) (Cy : 𝒜b ⥤ 𝒴) (PB₁ PB₂ : 𝒴 ⥤ 𝒳) (J₁ : 𝒳 ⥤ 𝒬) (J₂ : 𝒳 ⥤ 𝒰)
    (R₁ P₁ : 𝒬 ⥤ 𝒴) (R₂ P₂ : 𝒰 ⥤ 𝒴) (z₁ : R₁ ⟶ P₁) (z₂ : R₂ ⟶ P₂)
    (κ₁ : Cx ⟶ Cy ⋙ PB₁) (κ₂ : Cx ⟶ Cy ⋙ PB₂)
    (ST₁ : (PB₁ ⋙ J₁) ⋙ P₁ ⟶ 𝟭 𝒴) (ST₂ : (PB₂ ⋙ J₂) ⋙ P₂ ⟶ 𝟭 𝒴)
    (Q₁ : PB₁ ⋙ J₁ ⋙ R₁ ⟶ 𝟭 𝒴) (Q₂ : PB₂ ⋙ J₂ ⋙ R₂ ⟶ 𝟭 𝒴)
    (S₁ : Cx ⋙ J₁ ⋙ R₁ ⟶ Cy) (S₂ : Cx ⋙ J₂ ⋙ R₂ ⟶ Cy) (L : 𝒜b)
    (I : (Cx ⋙ J₂ ⋙ R₂).obj L ⟶ (Cx ⋙ J₁ ⋙ R₁).obj L)
    (m : P₁.obj (J₁.obj (Cx.obj L)) ⟶ P₂.obj (J₂.obj (Cx.obj L)))
    (hσ₁ : S₁.app L = (J₁ ⋙ R₁).map (κ₁.app L) ≫ Q₁.app (Cy.obj L))
    (hq₁ : Q₁.app (Cy.obj L) = z₁.app (J₁.obj (PB₁.obj (Cy.obj L))) ≫ ST₁.app (Cy.obj L))
    (hσ₂ : S₂.app L = (J₂ ⋙ R₂).map (κ₂.app L) ≫ Q₂.app (Cy.obj L))
    (hq₂ : Q₂.app (Cy.obj L) = z₂.app (J₂.obj (PB₂.obj (Cy.obj L))) ≫ ST₂.app (Cy.obj L))
    (hT : P₁.map (J₁.map (κ₁.app L)) ≫ ST₁.app (Cy.obj L) =
      m ≫ P₂.map (J₂.map (κ₂.app L)) ≫ ST₂.app (Cy.obj L))
    (hZ : I ≫ z₁.app (J₁.obj (Cx.obj L)) ≫ m = z₂.app (J₂.obj (Cx.obj L))) :
    I ≫ S₁.app L = S₂.app L := by
  have n₁ := z₁.naturality (J₁.map (κ₁.app L))
  have n₂ := z₂.naturality (J₂.map (κ₂.app L))
  rw [hσ₁, hq₁, hσ₂, hq₂]
  simp only [Functor.comp_map] at n₁ n₂ hT ⊢
  rw [reassoc_of% n₁, hT, reassoc_of% n₂, ← hZ]
  simp only [Category.assoc]

private lemma fin3 {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ X₄ : 𝒞} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
    (g : X₁ ⟶ X₄) (s : X₄ ⟶ X₃) (m : X₀ ⟶ X₄) (hm : m = a ≫ g) (h : g ≫ s = b ≫ c) :
    𝟙 X₀ ≫ a ≫ b ≫ c = m ≫ s := by
  subst hm
  rw [Category.id_comp, Category.assoc, h]

set_option backward.isDefEq.respectTransparency.types false in
private lemma thetaZero {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (Λ : SmallEtaleAbelianSheaf U) :
    (shriekHigherNatIso i r (2 * 0)).hom.app Λ ≫ (higherDirectImageZeroIso r).hom.app ((shriek i).obj Λ) =
      (Hp _ ((2 * 0 : ℕ) : ℤ)).map ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
      (sH ((2 * 0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app
        ((smallEtalePushforward r).obj ((shriek i).obj Λ)) := by
  have : (smallEtalePushforward r).PreservesInjectiveObjects :=
    ⟨fun {_} _ ↦ WeilConjectures.TraceFormula.Proj.injective_pushforward r _⟩
  have h2 : (higherDirectImageRightDerivedNatIso r (2 * 0)).inv.app ((shriek i).obj Λ) ≫ (higherDirectImageZeroIso r).hom.app ((shriek i).obj Λ) =
      (smallEtalePushforward r).rightDerivedZeroIsoSelf.hom.app ((shriek i).obj Λ) := by
    simp [higherDirectImageRightDerivedNatIso]
  have h3 := rightDerivedPlusReadNatIso_zero_exact (smallEtalePushforward r) ((shriek i).obj Λ)
  simp only [shriekHigherNatIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Category.id_comp, Category.assoc, Functor.comp_map]
  erw [h2]
  exact fin3 _ _ _ _ _ _ (Functor.map_comp _ _ _) h3

private lemma z_abs {𝒟 𝒜 : Type*} [Category* 𝒟] [Category* 𝒜] (H : 𝒟 ⥤ 𝒜) (S : 𝒜 ⥤ 𝒟) (σ : S ⋙ H ≅ 𝟭 𝒜)
    {D₁ D₂ E₁ E₂ F₁ F₂ : 𝒟} {R₁ R₂ M₁ M₂ M₃ : 𝒜} (θ₁ : H.obj D₁ ≅ R₁) (θ₂ : H.obj D₂ ≅ R₂)
    (z₁ : R₁ ⟶ M₁) (z₂ : R₂ ⟶ M₃) (dom : D₂ ⟶ D₁)
    (a₁ : D₁ ⟶ E₁) (b₁ : E₁ ⟶ F₁) (c₁ : F₁ ⟶ S.obj M₁)
    (a₂ : D₂ ⟶ E₂) (b₂ : E₂ ⟶ F₂) (c₂ : F₂ ⟶ S.obj M₃) (x : M₁ ⟶ M₂) (c : M₂ ≅ M₃)
    (t1 : θ₁.hom ≫ z₁ = H.map (a₁ ≫ b₁ ≫ c₁) ≫ σ.hom.app M₁)
    (t2 : θ₂.hom ≫ z₂ = H.map (a₂ ≫ b₂ ≫ c₂) ≫ σ.hom.app M₃)
    (e : dom ≫ a₁ ≫ b₁ ≫ c₁ ≫ S.map x = a₂ ≫ b₂ ≫ c₂ ≫ S.map c.inv) :
    θ₂.inv ≫ H.map dom ≫ θ₁.hom ≫ z₁ ≫ x ≫ c.hom = z₂ := by
  have n₁ := σ.hom.naturality x
  have n₂ := σ.hom.naturality c.hom
  simp only [Functor.comp_map, Functor.id_map] at n₁ n₂
  have e' : dom ≫ a₁ ≫ b₁ ≫ c₁ ≫ S.map x ≫ S.map c.hom = a₂ ≫ b₂ ≫ c₂ := by
    have h := congrArg (· ≫ S.map c.hom) e
    simp only [Category.assoc] at h
    rw [h, ← S.map_comp, c.inv_hom_id, S.map_id, Category.comp_id]
  rw [reassoc_of% t1, ← reassoc_of% n₁, ← n₂, ← H.map_comp_assoc, ← H.map_comp_assoc, ← H.map_comp_assoc]
  simp only [Category.assoc]
  rw [e', ← t2, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency.types false in
private lemma ind_zero_read {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime] {X W Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q) [IsFinite a]
    (ha : LocallyProjective K a) (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k)
    (q : Q ⟶ S) [IsFinite q] [LocallyOfFiniteType ((a ≫ q) ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [QuasiCompact u]
    (haq : LocallyProjective K (a ≫ q)) (hq : LocallyProjective K q) (hf : u ≫ a ≫ q = k ≫ q) (ν : ℕ) :
    (lerayIndependentHigher w u (a ≫ q) k q haq hq hf (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (2 * 0)).hom.app ν ≫
      (higherDirectImageZeroIso q).hom.app ((shriek k).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (PF q).map (dominatedExchange u a k H ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforwardComp a q).hom.app ((shriek u).obj ((CurveTr.Dsh ℓ X).obj ν)) =
    (higherDirectImageZeroIso (a ≫ q)).hom.app ((shriek u).obj ((CurveTr.Dsh ℓ X).obj ν)) := by
  have e := lerayDominatedNatIso_finite_degreeZero ℓ u a ha k H q ν
  have t1 := thetaZero k q ((CurveTr.Dsh ℓ X).obj ν)
  have t2 := thetaZero u (a ≫ q) ((CurveTr.Dsh ℓ X).obj ν)
  rw [lerayIndependentHigher_hom_app,
    lerayIndependentNatIso_eq_dominated w k q u a ha haq hq hf H]
  simp only [Category.assoc]
  exact z_abs (Hp _ ((2 * 0 : ℕ) : ℤ)) (Sp _ 0) (sH ((2 * 0 : ℕ) : ℤ))
    ((shriekHigherNatIso k q (2 * 0)).app _) ((shriekHigherNatIso u (a ≫ q) (2 * 0)).app _) _ _ _ _ _ _ _ _ _ _
    ((smallEtalePushforwardComp a q).app _) t1 t2 e

set_option backward.isDefEq.respectTransparency.types false in
private theorem rat_d_core (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [PerfectField K] {X Y P : Scheme.{0}}
    (w : Y ⟶ Spec (.of K)) [TopologicalSpace.NoetherianSpace X]
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) [IsFinite p] [LocallyOfFiniteType (p ≫ w)]
    (ha : LocallyProjective K p)
    {u₁ : X ⟶ Y} [Flat u₁] [LocallyOfFinitePresentation u₁] (fac₁ : j ≫ p = u₁)
    (σ : Const X ⋙ RfShriek.higher j p 0 ⟶ Const Y)
    (hσ : σ = qfTraceConst ({ P := P, j := j, p := p, fac := fac₁ } : Model u₁))
    {T : Scheme.{0}} (i : X ⟶ T) [IsOpenImmersion i] (r : T ⟶ P)
    [IsFinite r] (hr : LocallyProjective K r) [IsFinite (r ≫ p)]
    [LocallyOfFiniteType ((r ≫ p) ≫ w)] (ha'' : LocallyProjective K (r ≫ p))
    (H : IsPullback i (𝟙 X) r j) (hf : i ≫ r ≫ p = j ≫ p)
    {u₂ : X ⟶ Y} [Flat u₂] [LocallyOfFinitePresentation u₂] (fac₂ : i ≫ r ≫ p = u₂)
    (τ : Const X ⋙ RfShriek.higher i (r ≫ p) 0 ⟶ Const Y)
    (hτ : τ = qfTraceConst ({ P := T, j := i, p := r ≫ p, fac := fac₂ } : Model u₂)) (ν : ℕ) :
    (lerayIndependentHigher w i (r ≫ p) j p ha'' ha hf (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (2 * 0)).hom.app ν ≫
        σ.app ((CurveTr.Lseq ℓ).obj ν) =
      τ.app ((CurveTr.Lseq ℓ).obj ν) := by
  subst fac₁ fac₂
  rw [rd_qfcE_eq] at hσ hτ
  subst hσ hτ
  haveI : QuasiCompact i := inferInstance
  have hz := ind_zero_read ℓ w i r hr j H p ha'' ha hf ν
  exact core_abs (Const X) (Const Y) (smallEtalePullback (j ≫ p))
    (smallEtalePullback (i ≫ r ≫ p)) (shriek j) (shriek i) (higherDirectImage p 0) (PF p)
    (higherDirectImage (r ≫ p) 0) (PF (r ≫ p)) (higherDirectImageZeroIso p).hom
    (higherDirectImageZeroIso (r ≫ p)).hom
    (smallEtalePullbackConstantIso (j ≫ p)).inv (smallEtalePullbackConstantIso (i ≫ r ≫ p)).inv
    (supportedTrace j p) (supportedTrace i (r ≫ p)) (rdqfE j p) (rdqfE i (r ≫ p)) (rdqfcE j p)
    (rdqfcE i (r ≫ p)) ((CurveTr.Lseq ℓ).obj ν) _ _
    (rd_qfcE_app j p _) (rd_qfE_app j p _) (rd_qfcE_app i (r ≫ p) _) (rd_qfE_app i (r ≫ p) _)
    (tr_const i j H p _) hz

private lemma nat_ext_abs {D 𝒜 𝒳 𝒴 : Type*} [Category* D] [Category* 𝒜] [Category* 𝒳] [Category* 𝒴]
    (L : D ⥤ 𝒜) (C : 𝒜 ⥤ 𝒳) (F F'' : 𝒳 ⥤ 𝒴) (M : 𝒜 ⥤ 𝒴) (I : (L ⋙ C) ⋙ F'' ⟶ (L ⋙ C) ⋙ F)
    (σ : C ⋙ F ⟶ M) (σ'' : C ⋙ F'' ⟶ M) (h : ∀ ν, I.app ν ≫ σ.app (L.obj ν) = σ''.app (L.obj ν)) :
    I ≫ (Functor.associator L C F).hom ≫ Functor.whiskerLeft L σ =
      (Functor.associator L C F'').hom ≫ Functor.whiskerLeft L σ'' := by
  ext ν
  simpa using h ν

set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero trace and a dominating finite model -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K]
    [PerfectField K] {X Y : Scheme.{0}} (w : Y ⟶ Spec (.of K)) (u : X ⟶ Y) [Flat u]
    [LocallyOfFinitePresentation u] [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] [LocallyOfFiniteType (a.p ≫ w)] (ha : LocallyProjective K a.p)
    {T : Scheme.{0}} (i : X ⟶ T) [IsOpenImmersion i] (q'' : T ⟶ Y) [IsFinite q'']
    [LocallyOfFiniteType (q'' ≫ w)] (ha'' : LocallyProjective K q'')
    (r : T ⟶ a.P) [IsFinite r] (hr : LocallyProjective K r) (hrp : r ≫ a.p = q'')
    (H : IsPullback i (𝟙 X) r a.j) (hf : i ≫ q'' = a.j ≫ a.p) (fac : i ≫ q'' = u)
    (τ : Const X ⋙ RfShriek.higher i q'' 0 ⟶ Const Y)
    (hτ : τ = qfTraceConst ({ P := T, j := i, p := q'', fac := fac } : Model u)) :
    (lerayIndependentHigher w i q'' a.j a.p ha'' ha hf (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (2 * 0)).hom ≫
        (Functor.associator (CurveTr.Lseq ℓ) (Const X) (higher a 0)).hom ≫
        Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) =
      (Functor.associator (CurveTr.Lseq ℓ) (Const X) (RfShriek.higher i q'' 0)).hom ≫
        Functor.whiskerLeft (CurveTr.Lseq ℓ) τ := by
  subst hrp
  exact nat_ext_abs (CurveTr.Lseq ℓ) (Const X) _ _ (Const Y) _ _ _
    (fun ν ↦ rat_d_core ℓ w a.j a.p ha a.fac (qfTraceConst a) rfl i r hr ha'' H hf fac τ hτ ν)

end WeilConjectures.Etale
end

end
