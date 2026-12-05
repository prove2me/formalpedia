-- Prove2me | Theorems.hex_2a.hex_66.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_homology_single
-- name    : WeilConjectures.Etale.lerayLevelDiagram_comp_homology_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:24:58.956065+00:00
-- url     : https://prove2.me/theorems/2a66777a-404b-5b79-9884-66f36bcf7bba
-- title:
--   Leray level diagrams are stable under taking a cohomology sheaf placed in degree zero
-- statement:
--   If $E$ is a Leray level diagram on $X$ and $m\in\mathbb Z$, then $E$ followed by the cohomology sheaf $H^m$ and the single complex in degree $0$ is a Leray level diagram.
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

theorem WeilConjectures.Etale.lerayLevelDiagram_comp_homology_single {X : Scheme.{0}} {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) (m : ℤ) :
    LerayLevelDiagram (E ⋙ DerivedCategory.Plus.homologyFunctor _ m ⋙
      DerivedCategory.Plus.singleFunctor _ 0) := by sorry
