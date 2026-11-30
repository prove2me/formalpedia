-- Prove2me | Theorems.hex_12.hex_2e.Thm_Scott1980_Neighborhood_example84a
-- name    : Scott1980.Neighborhood.example84a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:26.073283+00:00
-- url     : https://prove2.me/theorems/122e7be4-4c5b-51a6-83bc-27f7fa960cb9
-- title:
--   Neighborhood: example84a
-- statement:
--   **Example 8.4(a) (Scott 1981, PRG-19), final statement.** If `D` is not trivial (`u ≠ ⊥`),
--   `a(x) = fade(check(x), u)` is a retraction on `D` whose range is isomorphic to `O = {{0},{0,1}}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean#L451-L453
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean#L451-L453

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α : Type*} {D : NeighborhoodSystem α}
variable (u : D.Element) (hu : u ≠ D.bot)

theorem Scott1980.Neighborhood.example84a (hu : u ≠ D.bot) :
    IsRetraction (a u) ∧ Nonempty (O.Element ≃o {y : D.Element // (a u).toElementMap y = y}) := by sorry
