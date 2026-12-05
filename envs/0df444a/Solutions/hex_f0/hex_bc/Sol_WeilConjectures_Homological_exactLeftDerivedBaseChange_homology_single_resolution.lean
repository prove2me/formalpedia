-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedBaseChange_homology_single_resolution
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:57.304419+00:00
-- url     : https://prove2.me/submissions/1a070df8-e439-4fe6-b607-abe18c092a2b

import Mathlib
import Theorems.hex_24.hex_95.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_homology_single_resolution_int
import Theorems.hex_4c.hex_a9.Thm_WeilConjectures_Homological_extendMapG_comp_id
import Theorems.hex_4d.hex_f4.Thm_WeilConjectures_Homological_mapHomologyIso_inv_extendMapG_extendHomologyIso
import Theorems.hex_8e.hex_23.Thm_WeilConjectures_Homological_pushHomologyExtendNatIsoReadback_hom_app
import Theorems.hex_68.hex_39.Thm_WeilConjectures_Homological_resolutionBaseChange_extend

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedBaseChange_homology_single_resolution`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.TraceFormula.Proj (ψZ extendMapG)
open WeilConjectures.TraceFormula.Finiteness (homologyMapExactIso)
open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus exactPlusSingleNatIso derivedPushResolutionIso exactPlusHomologyNatIso cochainPlusHomologyNatIsoReadback derivedPushReadbackIso pushHomologyExtendNatIsoReadback)

namespace WeilConjectures.Homological

section Complexes


variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

end Complexes

section Resolution

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
  {X : A} (R : InjectiveResolution X) (R' : InjectiveResolution (L₁.obj X))
  (ψ : (L₁.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : L₁.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include hψ in

/-- Cohomology of the abstract derived base change map on resolutions indexed by $\mathbb N$ -/
theorem _root_.solution (n : ℕ) :
    (exactPlusHomologyNatIso L₂ n).inv.app
          (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app
              ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
            P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ 0).hom.app X)) ≫
          (derivedPushReadbackIso P' R' n).hom =
      L₂.map (derivedPushReadbackIso P R n).hom ≫
        (homologyMapExactIso L₂ ((P.mapHomologicalComplex _).obj R.cocomplex) n).inv ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex
                ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℕ)).app R.cocomplex ≫
              (P'.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) n := by
  have hZ := exactLeftDerivedBaseChange_homology_single_resolution_int adj₁ adj₂ ε R R' ψ hψ n
  have hr' : (derivedPushReadbackIso P' R' n).hom =
      (DerivedCategory.Plus.homologyFunctor D n).map (derivedPushResolutionIso P' R').hom ≫
        (cochainPlusHomologyNatIsoReadback D n).hom.app
          (P'.mapCochainComplexPlus.obj (resolutionPlus R')) ≫
          (pushHomologyExtendNatIsoReadback P' n).hom.app R'.cocomplex := rfl
  have hr : (derivedPushReadbackIso P R n).hom =
      (DerivedCategory.Plus.homologyFunctor C n).map (derivedPushResolutionIso P R).hom ≫
        (cochainPlusHomologyNatIsoReadback C n).hom.app
          (P.mapCochainComplexPlus.obj (resolutionPlus R)) ≫
          (pushHomologyExtendNatIsoReadback P n).hom.app R.cocomplex := rfl
  have hnat : ((HomologicalComplex.sc (P.mapCochainComplexPlus.obj (resolutionPlus R)).obj
          (n : ℤ)).mapHomologyIso L₂).inv ≫
        HomologicalComplex.homologyMap ((L₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extendMapG P ComplexShape.embeddingUpNat
            (𝟙 ((P.mapHomologicalComplex _).obj R.cocomplex)))) (n : ℤ) =
      L₂.map (HomologicalComplex.homologyMap (extendMapG P ComplexShape.embeddingUpNat
          (𝟙 ((P.mapHomologicalComplex _).obj R.cocomplex))) (n : ℤ)) ≫
        ((HomologicalComplex.sc (((P.mapHomologicalComplex _).obj R.cocomplex).extend
          ComplexShape.embeddingUpNat) (n : ℤ)).mapHomologyIso L₂).inv :=
    (ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) (n : ℤ)).map
        (extendMapG P ComplexShape.embeddingUpNat
          (𝟙 ((P.mapHomologicalComplex _).obj R.cocomplex)))) L₂).symm
  have hγ := mapHomologyIso_inv_extendMapG_extendHomologyIso L₂
    ((P.mapHomologicalComplex _).obj R.cocomplex) n
  have hT : ((HomologicalComplex.sc (P.mapCochainComplexPlus.obj (resolutionPlus R)).obj
          (n : ℤ)).mapHomologyIso L₂).inv ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex
              ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app R.cochainComplex ≫
            (P'.mapHomologicalComplex (ComplexShape.up ℤ)).map (ψZ L₁ R R' ψ)) (n : ℤ) ≫
          (pushHomologyExtendNatIsoReadback P' n).hom.app R'.cocomplex =
      L₂.map ((pushHomologyExtendNatIsoReadback P n).hom.app R.cocomplex) ≫
        (homologyMapExactIso L₂ ((P.mapHomologicalComplex _).obj R.cocomplex) n).inv ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex
                ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℕ)).app R.cocomplex ≫
              (P'.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) n := by
    rw [pushHomologyExtendNatIsoReadback_hom_app, pushHomologyExtendNatIsoReadback_hom_app,
      ← HomologicalComplex.homologyMap_comp_assoc]
    erw [resolutionBaseChange_extend adj₁ adj₂ ε R R' ψ]
    rw [HomologicalComplex.homologyMap_comp_assoc,
      HomologicalComplex.extendHomologyIso_hom_naturality, extendMapG_comp_id,
      HomologicalComplex.homologyMap_comp_assoc]
    erw [reassoc_of% hnat]
    rw [L₂.map_comp, Category.assoc]
    erw [reassoc_of% hγ]
  rw [hr', reassoc_of% hZ, hr, L₂.map_comp, L₂.map_comp, L₂.map_comp]
  simp only [Category.assoc]
  rw [hT]

end Resolution

end WeilConjectures.Homological
end

end
