-- Prove2me | Theorems.hex_42.hex_bd.Thm_Scott1980_Neighborhood_toElementMap_idem
-- name    : Scott1980.Neighborhood.toElementMap_idem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:47:20.309165+00:00
-- url     : https://prove2.me/theorems/42bd7386-30dd-55e5-a88a-79f1f2c18073
-- title:
--   Neighborhood: to Element Map idem
-- statement:
--   Idempotency of a retraction at the element level: `a(a(z)) = a(z)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L222-L224
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L222-L224

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E}

theorem Scott1980.Neighborhood.toElementMap_idem {a : ApproximableMap E E} (ha : IsRetraction a) (z : E.Element) :
    a.toElementMap (a.toElementMap z) = a.toElementMap z := by sorry
