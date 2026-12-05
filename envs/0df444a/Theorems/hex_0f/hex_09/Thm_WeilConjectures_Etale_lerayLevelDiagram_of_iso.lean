-- Prove2me | Theorems.hex_0f.hex_09.Thm_WeilConjectures_Etale_lerayLevelDiagram_of_iso
-- name    : WeilConjectures.Etale.lerayLevelDiagram_of_iso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:24:54.708438+00:00
-- url     : https://prove2.me/theorems/0f094c38-1170-50ca-a2b2-5498be162702
-- title:
--   Leray level diagrams are stable under isomorphism
-- statement:
--   If $E\cong E'$ are diagrams in $D^+$ of abelian étale sheaves on $X$ and $E$ is a Leray level diagram, then so is $E'$.
--   A *Leray level diagram* (`LerayLevelDiagram E`) is a diagram $E$ in $D^+$ of abelian étale sheaves on $X$ each of whose values is isomorphic to the image, under the forgetful functor, of a complex of sheaves of $\mathbb Z/n$-modules for some $n\ne0$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open WeilConjectures.CurveTrace.CoefficientComplex WeilConjectures.CurveTrace.CoefficientComplex.Coefficients
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.lerayLevelDiagram_of_iso {X : Scheme.{0}} {D : Type*} [Category* D]
    {E E' : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)} (e : E ≅ E')
    (hE : LerayLevelDiagram E) : LerayLevelDiagram E' := by sorry
