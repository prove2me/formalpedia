-- Prove2me | Theorems.hex_1d.hex_51.Thm_WeilConjectures_Homological_exactPlusHomologyNatIso_hom_app_Q
-- name    : WeilConjectures.Homological.exactPlusHomologyNatIso_hom_app_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:08.442933+00:00
-- url     : https://prove2.me/theorems/1d5194e8-b9a1-58fd-959b-3d8ad0ab1770
-- title:
--   Exact functors commute with cohomology on the image of a complex
-- statement:
--   For an exact functor $F$, a bounded below complex $K$ and $n$, the identification $H^nF^+\cong FH^n$ at the image of $K$, read through the cohomology of complexes, is $H^n$ of $F^+K\cong F(K)$ followed by $H^n(F(K))\cong F(H^nK)$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso cochainPlusHomologyNatIsoReadback)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem WeilConjectures.Homological.exactPlusHomologyNatIso_hom_app_Q (K : CochainComplex.Plus C) (n : ℤ) :
    (exactPlusHomologyNatIso F n).hom.app (DerivedCategory.Plus.Q.obj K) ≫
        F.map ((cochainPlusHomologyNatIsoReadback C n).hom.app K) =
      (DerivedCategory.Plus.homologyFunctor D n).map (pullQIso F K).hom ≫
        (cochainPlusHomologyNatIsoReadback D n).hom.app (F.mapCochainComplexPlus.obj K) ≫
          ((K.obj.sc n).mapHomologyIso F).hom := by sorry
