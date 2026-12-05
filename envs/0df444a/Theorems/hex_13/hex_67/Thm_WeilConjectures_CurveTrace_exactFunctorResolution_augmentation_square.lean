-- Prove2me | Theorems.hex_13.hex_67.Thm_WeilConjectures_CurveTrace_exactFunctorResolution_augmentation_square
-- name    : WeilConjectures.CurveTrace.exactFunctorResolution_augmentation_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:20.514415+00:00
-- url     : https://prove2.me/theorems/1367e687-3220-5a95-96b6-b46638abfc4f
-- title:
--   An exact functor preserving injectives commutes with augmentations of injective resolutions in the derived category
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an exact additive functor of abelian categories preserving injective objects, and $R$ an injective resolution of $Y$. In the derived category, the augmentation of the resolution $F(R)$ of $F(Y)$ agrees, through the canonical comparison isomorphisms, with $F$ applied to the augmentation $Y\to R$.
-- source:
--   Auxiliary lemma of this formalization (homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution

open WeilConjectures
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [F.PreservesInjectiveObjects] {Y : C} (R : InjectiveResolution Y)

theorem WeilConjectures.CurveTrace.exactFunctorResolution_augmentation_square :
    (F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
      (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj Y) ≫
      DerivedCategory.Q.map (exactMappedInjectiveResolution F R).ι' ≫
      DerivedCategory.Q.map (exactMappedInjectiveResolutionCochainIso F R).hom =
    F.mapDerivedCategory.map
        ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y ≫ DerivedCategory.Q.map R.ι') ≫
      F.mapDerivedCategoryFactors.hom.app R.cochainComplex := by sorry
