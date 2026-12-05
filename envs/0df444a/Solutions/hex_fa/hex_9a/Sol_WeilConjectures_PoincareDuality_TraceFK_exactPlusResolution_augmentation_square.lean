-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.exactPlusResolution_augmentation_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:14.553027+00:00
-- url     : https://prove2.me/submissions/d06912a0-d577-49dc-886a-578b386b4bf9

import Mathlib
import Definitions.hex_8b.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKDerivedResolutionPlusNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_1b.hex_94.Def_WeilConjectures_TraceFormula_AdditivityLocClosed
import Theorems.hex_13.hex_67.Thm_WeilConjectures_CurveTrace_exactFunctorResolution_augmentation_square
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.exactPlusResolution_augmentation_square`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.TraceFormula.Proj (plusQIso)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem zeroUnit_single_ι (X : A) :
    DerivedCategory.Plus.ι.map ((exactPlusSingleNatIso F 0).hom.app X) =
      (F.mapDerivedCategorySingleFunctor 0).hom.app X := by
  let hFF : Functor.FullyFaithful
      ((Functor.whiskeringRight A (DerivedCategory.Plus B) (DerivedCategory B)).obj
        DerivedCategory.Plus.ι) :=
    (ObjectProperty.fullyFaithfulι _).whiskeringRight A
  let e := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (pullPlusιIso F) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A 0) _ ≪≫
    F.mapDerivedCategorySingleFunctor 0 ≪≫
    Functor.isoWhiskerLeft F (DerivedCategory.Plus.singleFunctorιIso B 0).symm ≪≫
    (Functor.associator _ _ _).symm
  have h := NatTrans.congr_app (hFF.map_preimage e.hom) X
  change DerivedCategory.Plus.ι.map ((hFF.preimageIso e).hom.app X) = e.hom.app X at h
  change DerivedCategory.Plus.ι.map ((hFF.preimageIso e).hom.app X) = _
  refine h.trans ?_
  simp only [e, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    DerivedCategory.Plus.singleFunctorιIso, pullPlusιIso,
    ObjectProperty.liftCompιIso, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  all_goals first | rfl | (erw [Category.id_comp, Category.id_comp, Category.comp_id])

private theorem zeroUnit_toResolution_ι {X : A} (R : InjectiveResolution X) :
    DerivedCategory.Plus.ι.map (toResolutionPlus R) =
      (DerivedCategory.singleFunctorIsoCompQ A 0).hom.app X ≫
        DerivedCategory.Q.map R.ι' ≫ (plusQIso (resolutionPlus R)).inv := by
  unfold toResolutionPlus
  exact DerivedCategory.Plus.ι.map_preimage _

variable [F.PreservesInjectiveObjects]

/-- Exact functors and augmentations of resolutions -/
theorem _root_.solution {X : A} (R : InjectiveResolution X) :
    let J := exactMappedInjectiveResolution F R
    let d : resolutionPlus J ≅ F.mapCochainComplexPlus.obj (resolutionPlus R) :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F R)
    (exactPlusSingleNatIso F 0).hom.app X ≫ toResolutionPlus J ≫
        DerivedCategory.Plus.Q.map d.hom =
      (pullPlus F).map (toResolutionPlus R) ≫ (mapPlusQIso F (resolutionPlus R)).hom := by
  intro J d
  let LR := resolutionPlus R
  let LJ := resolutionPlus J
  let FLR := F.mapCochainComplexPlus.obj LR
  have hQ := plusQIso_naturality d.hom
  have hS := zeroUnit_single_ι F X
  have hJ := zeroUnit_toResolution_ι J
  have hR := zeroUnit_toResolution_ι R
  have hR' : DerivedCategory.Plus.ι.map (toResolutionPlus R) ≫ (plusQIso LR).hom =
      (DerivedCategory.singleFunctorIsoCompQ A 0).hom.app X ≫
        DerivedCategory.Q.map R.ι' := by
    rw [hR]
    simp only [LR, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hm := congrArg F.mapDerivedCategory.map hR'
  rw [Functor.map_comp] at hm
  have hp : DerivedCategory.Plus.ι.map (mapPlusQIso F LR).hom ≫ (plusQIso FLR).hom =
      F.mapDerivedCategory.map (plusQIso LR).hom ≫
        F.mapDerivedCategoryFactors.hom.app LR.obj := by
    simp only [FLR, mapPlusQIso, Functor.preimageIso_hom, Functor.map_preimage,
      Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hr : DerivedCategory.Plus.ι.map ((pullPlus F).map (toResolutionPlus R)) =
      F.mapDerivedCategory.map (DerivedCategory.Plus.ι.map (toResolutionPlus R)) := rfl
  apply DerivedCategory.Plus.ι.map_injective
  apply (cancel_mono (plusQIso FLR).hom).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [hQ, hS, hJ, hp, hr]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hm]
  exact WeilConjectures.CurveTrace.exactFunctorResolution_augmentation_square F R

end WeilConjectures.PoincareDuality.TraceFK
end

end
