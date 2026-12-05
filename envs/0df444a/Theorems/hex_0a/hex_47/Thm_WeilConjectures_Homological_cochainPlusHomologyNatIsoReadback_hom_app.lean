-- Prove2me | Theorems.hex_0a.hex_47.Thm_WeilConjectures_Homological_cochainPlusHomologyNatIsoReadback_hom_app
-- name    : WeilConjectures.Homological.cochainPlusHomologyNatIsoReadback_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:43.042936+00:00
-- url     : https://prove2.me/theorems/0a474668-ba3b-5082-99c1-42ba1cb3031c
-- title:
--   Reading cohomology of a bounded below complex in the derived category
-- statement:
--   For a bounded below complex $K$ and $n\in\mathbb Z$, the identification $H^n$ in $D^+$ with $H^n$ of the complex (`cochainPlusHomologyNatIsoReadback`) is $H^n$ of the canonical isomorphism followed by the factorization of $H^n$ through $D$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (plusQIso)
open WeilConjectures.PoincareDuality.TraceFK (cochainPlusHomologyNatIsoReadback)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
omit [HasDerivedCategory D]

theorem WeilConjectures.Homological.cochainPlusHomologyNatIsoReadback_hom_app (K : CochainComplex.Plus C) (n : ℤ) :
    (cochainPlusHomologyNatIsoReadback C n).hom.app K =
      (DerivedCategory.homologyFunctor C n).map (plusQIso K).hom ≫
        (DerivedCategory.homologyFunctorFactors C n).hom.app K.obj := by sorry
