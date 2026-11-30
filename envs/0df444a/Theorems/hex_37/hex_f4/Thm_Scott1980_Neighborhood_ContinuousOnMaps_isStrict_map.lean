-- Prove2me | Theorems.hex_37.hex_f4.Thm_Scott1980_Neighborhood_ContinuousOnMaps_isStrict_map
-- name    : Scott1980.Neighborhood.ContinuousOnMaps.isStrict_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:27:36.681973+00:00
-- url     : https://prove2.me/theorems/37f4cb6b-6538-54ce-890b-eb5d08cf296a
-- title:
--   Continuous On Maps: is Strict map
-- statement:
--   A functor continuous on maps **preserves strictness** (so it genuinely lives on Scott's category
--   of domains and strict maps): if `f` is strict then so is `T(f)`. This is automatic from the witnessing
--   equation, whose left-hand side is the underlying map of a `StrictMap`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition68.lean#L95-L100
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition68.lean#L95-L100

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u

theorem Scott1980.Neighborhood.ContinuousOnMaps.isStrict_map {T : Endofunctor DomainObj} (h : ContinuousOnMaps T)
    {D E : DomainObj} (f : StrictMap D.sys E.sys) :
    IsStrict (T.map (X := D) (Y := E) f.1) := by sorry
