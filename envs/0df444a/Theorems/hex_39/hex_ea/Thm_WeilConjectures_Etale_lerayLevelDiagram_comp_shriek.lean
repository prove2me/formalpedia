-- Prove2me | Theorems.hex_39.hex_ea.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_shriek
-- name    : WeilConjectures.Etale.lerayLevelDiagram_comp_shriek
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:24:57.475+00:00
-- url     : https://prove2.me/theorems/39ea340b-7c64-57c3-a9e0-e63cbff96ee5
-- title:
--   Leray level diagrams are stable under derived compactly supported direct image
-- statement:
--   Let $i:X\to M$ be an open immersion and $r:M\to Y$. If $E$ is a Leray level diagram on $X$, then $E$ followed by the derived functor $R(i,r)_!=Rr_*\circ i_!$ on $D^+$ (`lerayShriekAb i r`) is a Leray level diagram on $Y$.
--   A *Leray level diagram* (`LerayLevelDiagram E`) is a diagram $E$ in $D^+$ of abelian étale sheaves on $X$ each of whose values is isomorphic to the image, under the forgetful functor, of a complex of sheaves of $\mathbb Z/n$-modules for some $n\ne0$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization (derived functors preserve $\mathbb Z/n$-module structures). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open WeilConjectures.CurveTrace.CoefficientComplex WeilConjectures.CurveTrace.CoefficientComplex.Coefficients
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.lerayLevelDiagram_comp_shriek {X M Y : Scheme.{0}} (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) : LerayLevelDiagram (E ⋙ lerayShriekAb i r) := by sorry
