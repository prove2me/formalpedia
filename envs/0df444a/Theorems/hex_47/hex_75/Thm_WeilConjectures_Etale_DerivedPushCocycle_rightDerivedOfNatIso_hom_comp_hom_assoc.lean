-- Prove2me | Theorems.hex_47.hex_75.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_hom_comp_hom_assoc
-- name    : WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_hom_comp_hom_assoc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:32.255211+00:00
-- url     : https://prove2.me/theorems/47758aca-fa43-54c6-819e-555ab8612e0f
-- title:
--   Composition of induced isomorphisms of right derived functors, with a tail
-- statement:
--   For $a:F\cong G$, $b:G\cong H$ and any $h:RH\to T$, $R(a)$ followed by $R(b)$ and $h$ equals $R(ab)$ followed by $h$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.14.16 (tag 05T2), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures WeilConjectures.Etale WeilConjectures.PoincareDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives A] [EnoughInjectives B]
omit [EnoughInjectives B]

theorem WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_hom_comp_hom_assoc {F G H : A ⥤ B} [F.Additive] [G.Additive]
    [H.Additive] (a : F ≅ G) (b : G ≅ H) {T : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
    (h : H.rightDerivedFunctorPlus ⟶ T) :
    (rightDerivedOfNatIso a).hom ≫ (rightDerivedOfNatIso b).hom ≫ h =
      (rightDerivedOfNatIso (a ≪≫ b)).hom ≫ h := by sorry
