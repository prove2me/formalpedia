-- Prove2me | Theorems.hex_39.hex_c0.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_fac_app
-- name    : WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:03.567539+00:00
-- url     : https://prove2.me/theorems/39c0d272-f24b-5d2f-a38b-dbffb5453e62
-- title:
--   The abstract derived base change map read through the derived units
-- statement:
--   In the abstract setting, for $K\in K^+$, $L_2^+$ of the derived unit of $P$ followed by the derived base change map equals the image of the termwise mate followed by the derived unit of $P'$ and $L_1^+$ commuting with $K^+$.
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

theorem WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (K : HomotopyCategory.Plus A) :
    (pullPlus L₂).map (P.rightDerivedFunctorPlusUnit.app K) ≫
        (exactLeftDerivedBaseChange adj₁ adj₂ ε).app (DerivedCategory.Plus.Qh.obj K) =
      (pullFactors L₂).hom.app (P.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map
          (((mateEquiv (mapHomotopyCategoryPlusAdjunction adj₁)
              (mapHomotopyCategoryPlusAdjunction adj₂)).symm
            (mapHomotopyCategoryPlusExchange ε)).app K) ≫
          P'.rightDerivedFunctorPlusUnit.app (L₁.mapHomotopyCategoryPlus.obj K) ≫
            P'.rightDerivedFunctorPlus.map ((pullFactors L₁).inv.app K) := by sorry
