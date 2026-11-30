-- Prove2me | Theorems.hex_0f.hex_3d.Thm_Scott1980_Neighborhood_curryIso_apply
-- name    : Scott1980.Neighborhood.curryIso_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:15.959026+00:00
-- url     : https://prove2.me/theorems/0f3d4111-a5ec-575f-b29c-f33082edb42b
-- title:
--   Neighborhood: curry Iso apply
-- statement:
--   `curryIso V₀ V₁ V₂` sends a filter `x` to the filter of the curried least map (by definition).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L66-L67
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L66-L67

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_99.hex_a3.Def_Scott1980_Neighborhood_Exercise716
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.curryIso_apply (x : (funSpace (prod V₀ V₁) V₂).Element) :
    curryIso V₀ V₁ V₂ x = toFilter (curry (toApproxMap x)) := by sorry
