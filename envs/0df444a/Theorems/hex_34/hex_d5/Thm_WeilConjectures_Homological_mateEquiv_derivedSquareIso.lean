-- Prove2me | Theorems.hex_34.hex_d5.Thm_WeilConjectures_Homological_mateEquiv_derivedSquareIso
-- name    : WeilConjectures.Homological.mateEquiv_derivedSquareIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:28:24.406837+00:00
-- url     : https://prove2.me/theorems/34d5f87a-82ac-5bf8-91d2-64cd4b052c71
-- title:
--   Mates of exact adjunctions lift to derived categories
-- statement:
--   For adjunctions $a_1:L_1\dashv R_1$, $a_2:L_2\dashv R_2$ of exact functors, exact $G$, $H$, $\alpha:GL_2\cong L_1H$ and $\beta:R_1G\cong HR_2$ with $\beta$ the mate of $\alpha$, the mate of `derivedSquareIso α` for the derived adjunctions is `derivedSquareIso β`.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso
import Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)

theorem WeilConjectures.Homological.mateEquiv_derivedSquareIso (α : G ⋙ L₂ ≅ L₁ ⋙ H) (β : R₁ ⋙ G ≅ H ⋙ R₂)
    (hβ : mateEquiv a₁ a₂ α.hom = β.hom) :
    mateEquiv (exactDerivedAdjunction a₁) (exactDerivedAdjunction a₂) (derivedSquareIso α).hom =
      (derivedSquareIso β).hom := by sorry
