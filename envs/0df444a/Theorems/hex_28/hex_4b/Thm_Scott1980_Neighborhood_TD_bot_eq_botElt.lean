-- Prove2me | Theorems.hex_28.hex_4b.Thm_Scott1980_Neighborhood_TD_bot_eq_botElt
-- name    : Scott1980.Neighborhood.TD_bot_eq_botElt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:11.517+00:00
-- url     : https://prove2.me/theorems/284b628c-1900-43de-a406-b40cecf26ae8
-- title:
--   Neighborhood: TD bot eq bot Elt
-- statement:
--   **`TD.bot = Example23.botElt`.** These are the *same* element (`TD` and `Example23.T` are both
--   `Example12.neighborhoodSystem`), but not syntactically unifiable by `rfl` (the `abbrev`s don't
--   delta-reduce transparently through `NeighborhoodSystem.bot`'s field projection), so we prove it by
--   antisymmetry instead.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L165-L166
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L165-L166

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α β γ δ : Type*}

theorem Scott1980.Neighborhood.TD_bot_eq_botElt : TD.bot = Example23.botElt := by sorry
