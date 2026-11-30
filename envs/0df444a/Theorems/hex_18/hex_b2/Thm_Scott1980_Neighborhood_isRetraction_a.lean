-- Prove2me | Theorems.hex_18.hex_b2.Thm_Scott1980_Neighborhood_isRetraction_a
-- name    : Scott1980.Neighborhood.isRetraction_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:58:24.325648+00:00
-- url     : https://prove2.me/theorems/18b20180-00d1-5d84-af6c-c8021a6cefce
-- title:
--   Neighborhood: is Retraction a
-- statement:
--   **Example 8.4(a) (Scott 1981, PRG-19).** `a` is a retraction.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean#L305-L311
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean#L305-L311

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α : Type*} {D : NeighborhoodSystem α}
variable (u : D.Element) (hu : u ≠ D.bot)

theorem Scott1980.Neighborhood.isRetraction_a (hu : u ≠ D.bot) : IsRetraction (a u) := by sorry
