-- Prove2me | Theorems.hex_17.hex_9f.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_eq_of_commuting_bot
-- name    : Scott1980.Neighborhood.ApproximableMap.fixElement_eq_of_commuting_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:29:23.332173+00:00
-- url     : https://prove2.me/theorems/179fef0c-b7ae-5333-bc3e-24d65a98b1be
-- title:
--   Approximable Map: fix Element eq of commuting bot
-- statement:
--   **Exercise 5.9 (Scott 1981, PRG-19).** If `f, g` commute and `f(⊥) = g(⊥)`, then
--   `fix(f) = fix(g)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L95-L143
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L95-L143

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.fixElement_eq_of_commuting_bot {f g : ApproximableMap V V} (hcomm : f.comp g = g.comp f)
    (hbot : f.toElementMap V.bot = g.toElementMap V.bot) :
    f.fixElement = g.fixElement := by sorry
