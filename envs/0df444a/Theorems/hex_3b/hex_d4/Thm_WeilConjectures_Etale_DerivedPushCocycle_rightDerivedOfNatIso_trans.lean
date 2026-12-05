-- Prove2me | Theorems.hex_3b.hex_d4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_trans
-- name    : WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_trans
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:32.61732+00:00
-- url     : https://prove2.me/theorems/3bd48195-b2a5-5e8f-9f6c-0443486c4d92
-- title:
--   Composite natural isomorphisms induce composite isomorphisms of right derived functors
-- statement:
--   For $a:F\cong G$, $b:G\cong H$ additive, $R(ab)=R(a)R(b)$.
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

theorem WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_trans {F G H : A ⥤ B} [F.Additive] [G.Additive] [H.Additive]
    (a : F ≅ G) (b : G ≅ H) :
    rightDerivedOfNatIso (a ≪≫ b) = rightDerivedOfNatIso a ≪≫ rightDerivedOfNatIso b := by sorry
