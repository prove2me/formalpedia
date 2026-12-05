-- Prove2me | Theorems.hex_24.hex_95.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_homology_single_resolution_int
-- name    : WeilConjectures.Homological.exactLeftDerivedBaseChange_homology_single_resolution_int
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:00:10.216158+00:00
-- url     : https://prove2.me/theorems/24959188-48f4-5381-9435-7bcf93fabccc
-- title:
--   Cohomology of the abstract derived base change map on resolutions indexed by $\mathbb Z$
-- statement:
--   In the abstract setting, $H^n$ of the derived base change map at $X[0]$, read through $L_2$ commuting with $H^n$ and the resolutions, is the map induced on $H^n$ by the termwise mate followed by $P'(\psi)$.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive functors $P$, $P'$ with right derived functors on $D^+$, and an exchange isomorphism $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange adj₁ adj₂ ε` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$ (the mate of the derived exchange).
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24 (base change map constructed on resolutions); Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange
import Definitions.hex_21.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.TraceFormula.Proj (ψZ)
open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus exactPlusSingleNatIso derivedPushResolutionIso exactPlusHomologyNatIso cochainPlusHomologyNatIsoReadback)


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

theorem WeilConjectures.Homological.exactLeftDerivedBaseChange_homology_single_resolution_int (n : ℤ) :
    (exactPlusHomologyNatIso L₂ n).inv.app
          (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app
              ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
            P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ 0).hom.app X)) ≫
          (DerivedCategory.Plus.homologyFunctor D n).map (derivedPushResolutionIso P' R').hom ≫
            (cochainPlusHomologyNatIsoReadback D n).hom.app
              (P'.mapCochainComplexPlus.obj (resolutionPlus R')) =
      L₂.map ((DerivedCategory.Plus.homologyFunctor C n).map (derivedPushResolutionIso P R).hom ≫
          (cochainPlusHomologyNatIsoReadback C n).hom.app
            (P.mapCochainComplexPlus.obj (resolutionPlus R))) ≫
        ((HomologicalComplex.sc (P.mapCochainComplexPlus.obj (resolutionPlus R)).obj n).mapHomologyIso
          L₂).inv ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex
                ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app R.cochainComplex ≫
              (P'.mapHomologicalComplex (ComplexShape.up ℤ)).map (ψZ L₁ R R' ψ)) n := by sorry
