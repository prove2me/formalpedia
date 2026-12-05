-- Prove2me | Theorems.hex_12.hex_5f.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_fac_app_quotient
-- name    : WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:03.637559+00:00
-- url     : https://prove2.me/theorems/125fed31-7d0c-5fdc-9024-f2fd206dfcbd
-- title:
--   The abstract derived base change map on the image of a complex
-- statement:
--   The statement of `exactLeftDerivedBaseChange_fac_app` for $K$ the image of a bounded below complex $L$.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive functors $P$, $P'$ with right derived functors on $D^+$, and an exchange isomorphism $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange adj₁ adj₂ ε` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$ (the mate of the derived exchange).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24 (base change map constructed on resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app_quotient (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (L : CochainComplex.Plus A) :
    (pullPlus L₂).map (P.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient A).obj L)) ≫
        (exactLeftDerivedBaseChange adj₁ adj₂ ε).app
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)) =
      (pullFactors L₂).hom.app
          (P.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient A).obj L)) ≫
        DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient D).map
            (X := L₂.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj L))
            (Y := P'.mapCochainComplexPlus.obj (L₁.mapCochainComplexPlus.obj L))
            (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex
              ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app L.obj))) ≫
          P'.rightDerivedFunctorPlusUnit.app
            (L₁.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient A).obj L)) ≫
            P'.rightDerivedFunctorPlus.map
              ((pullFactors L₁).inv.app ((HomotopyCategory.Plus.quotient A).obj L)) := by sorry
