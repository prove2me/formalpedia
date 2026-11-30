-- Prove2me | Theorems.hex_0c.hex_e9.Thm_Scott1980_Neighborhood_isRetraction_cCombinator
-- name    : Scott1980.Neighborhood.isRetraction_cCombinator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:55.182643+00:00
-- url     : https://prove2.me/theorems/0ce9da50-f987-5145-9a3f-e0c5e9f65c84
-- title:
--   Neighborhood: is Retraction c Combinator
-- statement:
--   The Neighborhood construction uses the is Retraction c Combinator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825FixedPoint.lean#L110-L112
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825FixedPoint.lean#L110-L112

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isRetraction_cCombinator : IsRetraction cCombinator := by sorry
