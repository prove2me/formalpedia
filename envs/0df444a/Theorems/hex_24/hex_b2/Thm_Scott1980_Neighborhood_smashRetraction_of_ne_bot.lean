-- Prove2me | Theorems.hex_24.hex_b2.Thm_Scott1980_Neighborhood_smashRetraction_of_ne_bot
-- name    : Scott1980.Neighborhood.smashRetraction_of_ne_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:17:31.905128+00:00
-- url     : https://prove2.me/theorems/24b27cfd-db73-57b2-9c60-7a4ad17b45db
-- title:
--   Neighborhood: smash Retraction of ne bot
-- statement:
--   The Neighborhood construction uses the smash Retraction of ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L156-L166
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L156-L166

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.smashRetraction_of_ne_bot {z : (prod D E).Element} (hx : z.fst ≠ D.bot)
    (hy : z.snd ≠ E.bot) : smashRetraction.toElementMap z = z := by sorry
