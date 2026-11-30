-- Prove2me | Theorems.hex_2a.hex_eb.Thm_Scott1980_Neighborhood_piDApply_toElementMap_eq
-- name    : Scott1980.Neighborhood.piDApply_toElementMap_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:48.934384+00:00
-- url     : https://prove2.me/theorems/2aebe1ba-6403-511f-83fe-7996091f9f28
-- title:
--   Neighborhood: pi DApply to Element Map eq
-- statement:
--   Evaluating `piDApply d f` at an already-`subU`-projected point simplifies (via `subU`'s
--   idempotency) exactly to `toElementMap_piDApply`'s formula with `t` replaced by `subU.toElementMap
--   t` throughout. The key computational step behind `isRetraction_piD`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L313-L317
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L313-L317

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.piDApply_toElementMap_eq (d f : ApproximableMap U U) (t : U.Element) :
    (piDApply d f).toElementMap (subU.toElementMap t) =
      (toApproxMap (jArrow.toElementMap (subU.toElementMap (d.toElementMap
          (subU.toElementMap t))))).toElementMap (f.toElementMap (subU.toElementMap t)) := by sorry
