-- Prove2me | Theorems.hex_2e.hex_50.Thm_WeilConjectures_TraceFormula_Finiteness_isClosedImmersion_coprodDesc
-- name    : WeilConjectures.TraceFormula.Finiteness.isClosedImmersion_coprodDesc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:44.560831+00:00
-- url     : https://prove2.me/theorems/2e508c01-d9d3-5f73-aa3c-83ecbe5842f5
-- title:
--   Two closed immersions with disjoint images give a closed immersion of the disjoint union
-- statement:
--   Let $f:X\to S$ and $g:Y\to S$ be closed immersions of schemes with disjoint images. Then the induced map $X\sqcup Y\to S$ is a closed immersion.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
variable {X Y S : Scheme.{u}}

theorem WeilConjectures.TraceFormula.Finiteness.isClosedImmersion_coprodDesc (f : X ⟶ S) (g : Y ⟶ S) [IsClosedImmersion f]
    [IsClosedImmersion g] (hfg : Disjoint (Set.range f) (Set.range g)) :
    IsClosedImmersion (coprod.desc f g) := by sorry
