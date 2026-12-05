-- Prove2me | Theorems.hex_45.hex_83.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_app_single_derivedPushResolutionIso
-- name    : WeilConjectures.Homological.exactLeftDerivedBaseChange_app_single_derivedPushResolutionIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:18.623744+00:00
-- url     : https://prove2.me/theorems/4583a8c5-55f8-5b39-807e-3f27f10099be
-- title:
--   The abstract derived base change map at $X[0]$ through the resolution isomorphisms
-- statement:
--   In the abstract setting, the derived base change map at $X[0]$, followed by $RP'$ of $L_1^+(X[0])\cong(L_1X)[0]$ and the identification $RP'((L_1X)[0])\cong P'(R')$ (`derivedPushResolutionIso`), equals $L_2^+$ of $RP(X[0])\cong P(R)$ followed by the termwise mate and $P'(\psi)$.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive functors $P$, $P'$ with right derived functors on $D^+$, and an exchange isomorphism $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange adj₁ adj₂ ε` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$ (the mate of the derived exchange).
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24 (base change map constructed on resolutions); Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange
import Definitions.hex_79.hex_28.Def_WeilConjectures_Homological_ResolutionPlusComparison
import Definitions.hex_e6.hex_50.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushResolutionNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus exactPlusSingleNatIso derivedPushResolutionIso)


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
include hψ

theorem WeilConjectures.Homological.exactLeftDerivedBaseChange_app_single_derivedPushResolutionIso :
    (exactLeftDerivedBaseChange adj₁ adj₂ ε).app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
        P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ 0).hom.app X) ≫
          (derivedPushResolutionIso P' R').hom =
      (pullPlus L₂).map (derivedPushResolutionIso P R).hom ≫
        (pullQIso L₂ (P.mapCochainComplexPlus.obj (resolutionPlus R))).hom ≫
          DerivedCategory.Plus.Q.map
            (X := L₂.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj (resolutionPlus R)))
            (Y := P'.mapCochainComplexPlus.obj (resolutionPlus R'))
            (ObjectProperty.homMk
                (X := L₂.mapCochainComplexPlus.obj
                  (P.mapCochainComplexPlus.obj (resolutionPlus R)))
                (Y := P'.mapCochainComplexPlus.obj
                  (L₁.mapCochainComplexPlus.obj (resolutionPlus R)))
                ((NatTrans.mapHomologicalComplex
                  ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app
                    (resolutionPlus R).obj) ≫
              P'.mapCochainComplexPlus.map (resolutionPlusComparison L₁ R R' ψ)) := by sorry
