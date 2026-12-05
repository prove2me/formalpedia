-- Prove2me | Theorems.hex_33.hex_8e.Thm_WeilConjectures_PoincareDuality_TraceFK_rho_nativeComposition_unit_on_complex
-- name    : WeilConjectures.PoincareDuality.TraceFK.rho_nativeComposition_unit_on_complex
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:43.137826+00:00
-- url     : https://prove2.me/theorems/338e6ead-38cb-5cd5-ada8-6bb62d03ac24
-- title:
--   The derived composition and units
-- statement:
--   The native composition isomorphism is compatible with the units of the derived functors on complexes.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.TraceFormula
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
    [EnoughInjectives A] [EnoughInjectives B]
    (P : A ⥤ B) (G : B ⥤ D) (H : A ⥤ D)
    [P.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [P.PreservesInjectiveObjects]

theorem WeilConjectures.PoincareDuality.TraceFK.rho_nativeComposition_unit_on_complex
    (e : P ⋙ G ≅ H) (L : CochainComplex.Plus A) :
    (P ⋙ G).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (rightDerivedOfNatIso e).hom.app (DerivedCategory.Plus.Q.obj L) ≫
        (rho P e.inv).app (DerivedCategory.Plus.Q.obj L) =
      (P ⋙ G).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (rightDerivedCompositionNatIso P G).hom.app (DerivedCategory.Plus.Q.obj L) ≫
        G.rightDerivedFunctorPlus.map
          ((rightDerivedExactNatIso P).hom.app (DerivedCategory.Plus.Q.obj L)) := by sorry
