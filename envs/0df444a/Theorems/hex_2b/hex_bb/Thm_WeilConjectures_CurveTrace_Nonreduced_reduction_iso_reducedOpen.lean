-- Prove2me | Theorems.hex_2b.hex_bb.Thm_WeilConjectures_CurveTrace_Nonreduced_reduction_iso_reducedOpen
-- name    : WeilConjectures.CurveTrace.Nonreduced.reduction_iso_reducedOpen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:37:35.720064+00:00
-- url     : https://prove2.me/theorems/2bbb2ae7-b49a-5a1a-b99b-8d49c9121182
-- title:
--   The reduction of an open subscheme is the open subscheme of the reduction
-- statement:
--   For an open immersion $j:X\to P$ there is an isomorphism $e:X_{\mathrm{red}}\cong$ `reducedOpen j` (the open subscheme of $P_{\mathrm{red}}$ over $X$) compatible with the maps to $X$.
-- source:
--   Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.12.7 (tag 0356), p. 22. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem WeilConjectures.CurveTrace.Nonreduced.reduction_iso_reducedOpen {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] :
    ∃ e : reduction X ≅ reducedOpen j,
      e.hom ≫ reducedSourceMap j = reductionInclusion X := by sorry
