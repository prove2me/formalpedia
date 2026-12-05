-- Prove2me | Theorems.hex_06.hex_82.Thm_WeilConjectures_Homological_exactFunctor_augmentation_square_of_comparison
-- name    : WeilConjectures.Homological.exactFunctor_augmentation_square_of_comparison
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:11.565392+00:00
-- url     : https://prove2.me/theorems/0682fd57-e4cd-5986-9c50-f238ec9c59a1
-- title:
--   Augmentation square of a comparison of resolutions under an exact functor
-- statement:
--   For an exact functor $F$, an object $Y$ with an injective resolution $R$, a resolution $R'$ of $F(Y)$ and $\psi:F(R)\to R'$ over the identity, the image of $Y[0]\to R$ under $D(F)$ followed by $\psi$ is the augmentation $F(Y)[0]\to R'$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions); Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24 (base change map constructed on resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (ψZ)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (F.obj Y))
  (ψ : (F.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : F.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
include hψ

theorem WeilConjectures.Homological.exactFunctor_augmentation_square_of_comparison :
    (F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
        (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj Y) ≫
          DerivedCategory.Q.map R'.ι' =
      F.mapDerivedCategory.map
          ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y ≫ DerivedCategory.Q.map R.ι') ≫
        F.mapDerivedCategoryFactors.hom.app R.cochainComplex ≫
          DerivedCategory.Q.map (ψZ F R R' ψ) := by sorry
