-- Prove2me | Theorems.hex_37.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_commute_apply
-- name    : Scott1980.Neighborhood.ApproximableMap.commute_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:10:37.94314+00:00
-- url     : https://prove2.me/theorems/3731831f-6fa6-593d-8f61-ad0c500730ee
-- title:
--   Approximable Map: commute apply
-- statement:
--   Commutation `f ∘ g = g ∘ f` read elementwise: `f(g(x)) = g(f(x))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L41-L44
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L41-L44

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.commute_apply {f g : ApproximableMap V V} (hcomm : f.comp g = g.comp f) (x : V.Element) :
    f.toElementMap (g.toElementMap x) = g.toElementMap (f.toElementMap x) := by sorry
