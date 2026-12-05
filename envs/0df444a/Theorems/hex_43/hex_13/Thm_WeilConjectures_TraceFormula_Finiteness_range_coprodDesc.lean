-- Prove2me | Theorems.hex_43.hex_13.Thm_WeilConjectures_TraceFormula_Finiteness_range_coprodDesc
-- name    : WeilConjectures.TraceFormula.Finiteness.range_coprodDesc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:45.466713+00:00
-- url     : https://prove2.me/theorems/431305d0-0bcb-563b-a451-0799389c6bb1
-- title:
--   The image of a map from a disjoint union of schemes is the union of the images
-- statement:
--   For morphisms of schemes $f:X\to S$ and $g:Y\to S$, the image of the induced map $X\sqcup Y\to S$ is the union of the images of $f$ and $g$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
variable {X Y S : Scheme.{u}}

theorem WeilConjectures.TraceFormula.Finiteness.range_coprodDesc (f : X ⟶ S) (g : Y ⟶ S) :
    Set.range (coprod.desc f g) = Set.range f ∪ Set.range g := by sorry
