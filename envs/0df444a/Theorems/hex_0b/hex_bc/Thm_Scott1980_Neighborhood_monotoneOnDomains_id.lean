-- Prove2me | Theorems.hex_0b.hex_bc.Thm_Scott1980_Neighborhood_monotoneOnDomains_id
-- name    : Scott1980.Neighborhood.monotoneOnDomains_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:28:02.990367+00:00
-- url     : https://prove2.me/theorems/0bbc115b-f82d-566d-884a-37e2c4fae2a8
-- title:
--   Neighborhood: monotone On Domains id
-- statement:
--   The **identity functor is monotone on domains**: it fixes objects and maps, so `T(D) ◁ T(E)` is
--   just `D ◁ E` and the projection pair is unchanged.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition613.lean#L95-L97
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition613.lean#L95-L97

import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe w

theorem Scott1980.Neighborhood.monotoneOnDomains_id : MonotoneOnDomains (idEndofunctor DomainObj.{w}) := by sorry
