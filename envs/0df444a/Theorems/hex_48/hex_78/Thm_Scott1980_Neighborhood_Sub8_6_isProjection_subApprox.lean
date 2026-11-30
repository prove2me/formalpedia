-- Prove2me | Theorems.hex_48.hex_78.Thm_Scott1980_Neighborhood_Sub8_6_isProjection_subApprox
-- name    : Scott1980.Neighborhood.Sub8_6.isProjection_subApprox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:38:30.830435+00:00
-- url     : https://prove2.me/theorems/4878e093-6119-5f21-afef-694db87ffeef
-- title:
--   Sub8 6: is Projection sub Approx
-- statement:
--   **`sub` is itself a *projection* on the function space `(E → E)`** (half of Theorem 8.6's
--   second clause; the other half, `IsFinitary subApprox`, is below).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L383-L384
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L383-L384

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Sub8_6

theorem Scott1980.Neighborhood.Sub8_6.isProjection_subApprox : IsProjection (subApprox (E := E)) := by sorry
