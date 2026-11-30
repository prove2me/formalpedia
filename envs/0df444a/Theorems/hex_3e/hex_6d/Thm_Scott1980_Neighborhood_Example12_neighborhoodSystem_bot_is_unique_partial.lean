-- Prove2me | Theorems.hex_3e.hex_6d.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_bot_is_unique_partial
-- name    : Scott1980.Neighborhood.Example12.neighborhoodSystem.bot_is_unique_partial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:54.299255+00:00
-- url     : https://prove2.me/theorems/3e6d7bf0-713a-51d0-9be5-e36ec2855101
-- title:
--   neighborhood System: bot is unique partial
-- statement:
--   The neighborhood System construction uses the bot is unique partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example12.lean#L286-L292
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example12.lean#L286-L292

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example12
open Scott1980.Neighborhood.Example12.neighborhoodSystem
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example12.neighborhoodSystem.bot_is_unique_partial (x : neighborhoodSystem.Element) :
    x ≠ elemZero → x ≠ elemOne → x = bot := by sorry
