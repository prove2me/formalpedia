-- Prove2me | solution 1 for WeilConjectures.CurveTrace.ParallelComponents.Comparison.semilinearResolutionMap_augmentation
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:21:56.765177+00:00
-- url     : https://prove2.me/submissions/14c863ae-ca0d-4c88-9efb-c0935cdaf6dc

import Mathlib
import Theorems.hex_93.hex_bd.Thm_WeilConjectures_CurveTrace_ParallelComponents_Comparison_pulledAugmentation_coefficient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.ParallelComponents.Comparison.semilinearResolutionMap_augmentation`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

theorem mapComplexComp_refl_hom {I : Type*} {c : ComplexShape I} (K : HomologicalComplex C c) :
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K).hom =
      𝟙 (((F ⋙ G).mapHomologicalComplex c).obj K) := by
  ext i
  simp [Functor.mapHomologicalComplexCompIso]
  rfl

end WeilConjectures.CurveTrace
end

end

section

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushAutIsoA WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushAutIsoB

set_option Elab.async false

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb WeilConjectures.CurveTrace.ParallelComponents.Comparison.pushedResolutionUnit

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
  (a : Aut X) (b : Aut Y) (h : b.hom ≫ f = f ≫ a.hom)
  (F H : SmallEtaleAbelianSheaf Y) (v : (smallEtalePullback b.hom).obj F ⟶ H)

include h in

theorem semilinear_single_square :
    (singleMapHomologicalComplex (smallEtalePullback a.hom) (ComplexShape.up ℤ) 0).inv.app
        ((smallEtalePushforward f).obj F) ≫
      ((smallEtalePullback a.hom).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((smallEtalePushforward f).mapCochainComplexSingleFunctor 0).inv.app F) ≫
      (NatTrans.mapHomologicalComplex (bcMap (finiteSemilinearSquare f a b h)) (ComplexShape.up ℤ)).app
        ((CochainComplex.singleFunctor (SmallEtaleAbelianSheaf Y) 0).obj F) ≫
      ((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((smallEtalePullback b.hom).mapCochainComplexSingleFunctor 0).hom.app F ≫
          (CochainComplex.singleFunctor (SmallEtaleAbelianSheaf Y) 0).map v) =
    (CochainComplex.singleFunctor (SmallEtaleAbelianSheaf X) 0).map
        (finiteSemilinearCoefficientMap f a b h F H v) ≫
      ((smallEtalePushforward f).mapCochainComplexSingleFunctor 0).inv.app H := by
  apply HomologicalComplex.from_single_hom_ext
  simp [finiteSemilinearCoefficientMap, Functor.mapCochainComplexSingleFunctor,
    singleMapHomologicalComplex, CochainComplex.singleFunctor, CochainComplex.singleFunctors]
  simp only [single_map_f_self, Category.assoc]
  rfl

include h in

/-- The semilinear resolution map is compatible with augmentations -/
theorem _root_.solution :
    (singleMapHomologicalComplex (smallEtalePullback a.hom) (ComplexShape.up ℤ) 0).inv.app
        ((smallEtalePushforward f).obj F) ≫
      ((smallEtalePullback a.hom).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (pushedAugmentation f F).hom ≫ semilinearResolutionMap f a b h F H v =
    (Godement.Normalized.singleCoefficientMap X (finiteSemilinearCoefficientMap f a b h F H v)).hom ≫
      (pushedAugmentation f H).hom := by
  have hA : (pushedAugmentation f F).hom =
      ((smallEtalePushforward f).mapCochainComplexSingleFunctor 0).inv.app F ≫
        ((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Godement.Normalized.augmentationPlus Y F).hom := rfl
  have hA' : (pushedAugmentation f H).hom =
      ((smallEtalePushforward f).mapCochainComplexSingleFunctor 0).inv.app H ≫
        ((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Godement.Normalized.augmentationPlus Y H).hom := rfl
  have hN := (NatTrans.mapHomologicalComplex (bcMap (finiteSemilinearSquare f a b h))
    (ComplexShape.up ℤ)).naturality (Godement.Normalized.augmentationPlus Y F).hom
  have hP := pulledAugmentation_coefficient b F H v
  have hS := semilinear_single_square f a b h F H v
  rw [hA, hA', semilinearResolutionMap]
  erw [mapComplexComp_refl_inv, mapComplexComp_refl_hom, Category.id_comp]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  have hP' := congrArg (fun z => ((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).map z) hP
  simp only [Godement.pulledBaseChange, CategoryTheory.Functor.map_comp, Category.assoc] at hP' hS
  erw [Category.id_comp, reassoc_of% hN]
  erw [hP']
  erw [reassoc_of% hS]
  rfl

end WeilConjectures.CurveTrace.ParallelComponents.Comparison
end

end
