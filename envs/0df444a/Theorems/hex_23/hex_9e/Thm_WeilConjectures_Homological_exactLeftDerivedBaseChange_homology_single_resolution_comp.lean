-- Prove2me | Theorems.hex_23.hex_9e.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_homology_single_resolution_comp
-- name    : WeilConjectures.Homological.exactLeftDerivedBaseChange_homology_single_resolution_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:00:08.605821+00:00
-- url     : https://prove2.me/theorems/239e6d53-99e9-5c5a-8174-e7593931ecf8
-- title:
--   Cohomology of the abstract derived base change map, composed form
-- statement:
--   Variant of `exactLeftDerivedBaseChange_homology_single_resolution` composed with identifications $\sigma$, $\sigma'$ and maps $\tau$, $\tau'$, $b$ making the square commute.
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

open WeilConjectures.TraceFormula.Finiteness (homologyMapExactIso)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso exactPlusHomologyNatIso derivedPushReadbackIso)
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

theorem WeilConjectures.Homological.exactLeftDerivedBaseChange_homology_single_resolution_comp (n : ℕ) {W Z : C} {W' Z' : D}
    (σ : ((P.mapHomologicalComplex _).obj R.cocomplex).homology n ≅ W) (τ : W ⟶ Z)
    (σ' : ((P'.mapHomologicalComplex _).obj R'.cocomplex).homology n ≅ W') (τ' : W' ⟶ Z')
    (b : L₂.obj Z ⟶ Z')
    (β : (L₂.mapHomologicalComplex _).obj ((P.mapHomologicalComplex _).obj R.cocomplex) ⟶
      (P'.mapHomologicalComplex _).obj R'.cocomplex)
    (hβ : ∀ k, β.f k = ((mateEquiv adj₁ adj₂).symm ε.hom).app (R.cocomplex.X k) ≫ P'.map (ψ.f k))
    (hb : (homologyMapExactIso L₂ ((P.mapHomologicalComplex _).obj R.cocomplex) n).inv ≫
        HomologicalComplex.homologyMap β n ≫ σ'.hom ≫ τ' = L₂.map (σ.hom ≫ τ) ≫ b) :
    (exactPlusHomologyNatIso L₂ n).inv.app
          (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app
              ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
            P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ 0).hom.app X)) ≫
          (derivedPushReadbackIso P' R' n ≪≫ σ').hom ≫ τ' =
      L₂.map ((derivedPushReadbackIso P R n ≪≫ σ).hom ≫ τ) ≫ b := by sorry
