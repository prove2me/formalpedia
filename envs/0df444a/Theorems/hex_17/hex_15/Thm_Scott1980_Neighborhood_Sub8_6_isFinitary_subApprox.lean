-- Prove2me | Theorems.hex_17.hex_15.Thm_Scott1980_Neighborhood_Sub8_6_isFinitary_subApprox
-- name    : Scott1980.Neighborhood.Sub8_6.isFinitary_subApprox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:38:19.850863+00:00
-- url     : https://prove2.me/theorems/17159e1d-a4f3-5ba4-b97e-ad26ba7b49ed
-- title:
--   Sub8 6: is Finitary sub Approx
-- statement:
--   **Theorem 8.6(b)(ii) (Scott 1981, PRG-19).** `subApprox` is finitary: composing
--   `subApproxFixIso` with `finitaryProjectionSubsystemEquiv` and Proposition 6.11's
--   `subsystemReprIso` witnesses `Fix(subApprox)` as (order-isomorphic to) a genuine domain.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L420-L422
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L420-L422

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

theorem Scott1980.Neighborhood.Sub8_6.isFinitary_subApprox : IsFinitary (subApprox (E := E)) := by sorry
