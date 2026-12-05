-- Prove2me | Theorems.hex_15.hex_b0.Thm_WeilConjectures_TraceFormula_Glue_GoodV_of_plus
-- name    : WeilConjectures.TraceFormula.Glue.GoodV.of_plus
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:17.574181+00:00
-- url     : https://prove2.me/theorems/15b0508f-10bf-5696-8c35-ac94c80fb13c
-- title:
--   Vanishing over a closed subset for bounded-below complexes
-- statement:
--   Assume `GoodV g iZ` holds for $G[0]$ whenever $G$ satisfies `VanishOver g iZ`. Then for every $K$ in $D^+$ of abelian étale sheaves on $X$ whose cohomology sheaves all satisfy `VanishOver g iZ`, `GoodV g iZ K` holds.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_af.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanish

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Glue
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open FiniteFields.Etale Opposite Abelian ZeroObject
open WeilConjectures.Etale
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y Z : Scheme.{0}} (g : X ⟶ Y) (iZ : Z ⟶ Y)
variable {g iZ}

theorem WeilConjectures.TraceFormula.Glue.GoodV.of_plus (h0 : ∀ G, VanishOver g iZ G →
      GoodV g iZ ((DerivedCategory.Plus.singleFunctor _ 0).obj G))
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hK : ∀ i, VanishOver g iZ ((DerivedCategory.Plus.homologyFunctor _ i).obj K)) :
    GoodV g iZ K := by sorry
