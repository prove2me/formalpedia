-- Prove2me | Theorems.hex_2a.hex_46.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_shift
-- name    : WeilConjectures.Homological.exactLeftDerivedBaseChange_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:08.231177+00:00
-- url     : https://prove2.me/theorems/2a46c0d6-074d-52a7-bfc5-4f93004e18c4
-- title:
--   The derived base change map commutes with shifts
-- statement:
--   In the abstract setting, for $K\in D^+$, the derived base change map at $K[1]$, followed by $RP'$ of $L_1^+$ commuting with shifts and the shift step of $RP'$, equals $L_2^+$ of the shift step of $RP$, $L_2^+$ commuting with shifts, and the base change map at $K$ shifted by $1$.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive $P$, $P'$ with right derived functors on $D^+$, and $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$, and `baseChangeHomology … i k N` the induced map $L_2H^kRP(N[-i])\to H^kRP'(L_1N[-i])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.exactLeftDerivedBaseChange_shift (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
    (K : DerivedCategory.Plus A) :
    (exactLeftDerivedBaseChange adj₁ adj₂ ε).app (K⟦(1 : ℤ)⟧) ≫
        P'.rightDerivedFunctorPlus.map (((pullPlus L₁).commShiftIso (1 : ℤ)).hom.app K) ≫
        (rfShift P').app ((pullPlus L₁).obj K) =
      (pullPlus L₂).map ((rfShift P).app K) ≫
        ((pullPlus L₂).commShiftIso (1 : ℤ)).hom.app (P.rightDerivedFunctorPlus.obj K) ≫
        ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app K)⟦(1 : ℤ)⟧' := by sorry
