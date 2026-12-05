-- Prove2me | Theorems.hex_47.hex_f8.Thm_WeilConjectures_Homological_exactLeftDerivedRightAdjunction_counit_fac
-- name    : WeilConjectures.Homological.exactLeftDerivedRightAdjunction_counit_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:47.705172+00:00
-- url     : https://prove2.me/theorems/47f88566-bb91-5a1a-bff1-1624ffbc6361
-- title:
--   The counit of the derived adjunction on objects of the homotopy category
-- statement:
--   Let $F\dashv G$ with $F:C\to D$ exact and additive between abelian categories with derived categories, $D$ having enough injectives, and $F^+\dashv R^+G$ the derived adjunction on $D^+$ (Lean `exactLeftDerivedRightAdjunction`). For $Y\in K^+(D)$, $F^+$ of the unit of $R^+G$ at $Y$ followed by the counit at $Q(Y)$ equals the canonical isomorphism $F^+Q\cong QK^+(F)$ at $G(Y)$ followed by $Q$ of the counit of $K^+(F)\dashv K^+(G)$ at $Y$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 19.1 (tag 07A6), p. 37. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_8a.Def_WeilConjectures_Homological_ExactLeftDerivedRightAdjunction

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [EnoughInjectives D]

theorem WeilConjectures.Homological.exactLeftDerivedRightAdjunction_counit_fac (adj : F ⊣ G) (Y : HomotopyCategory.Plus D) :
    (pullPlus F).map (G.rightDerivedFunctorPlusUnit.app Y) ≫
        (exactLeftDerivedRightAdjunction adj).counit.app (DerivedCategory.Plus.Qh.obj Y) =
      (pullFactors F).hom.app (G.mapHomotopyCategoryPlus.obj Y) ≫
        DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusAdjunction adj).counit.app Y) := by sorry
