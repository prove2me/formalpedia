-- Prove2me | Theorems.hex_2b.hex_b0.Thm_Scott1980_Neighborhood_Exercise419_one_def_strBot
-- name    : Scott1980.Neighborhood.Exercise419.one_def_strBot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:28:49.718225+00:00
-- url     : https://prove2.me/theorems/2bb069cc-12d1-4601-ae32-50f7c8b3d25d
-- title:
--   Exercise419: one def str Bot
-- statement:
--   **Exercise 4.19 (Scott 1981, PRG-19).** The same defining equation holds on every partial
--   element `σ⊥` — including `⊥ = []⊥` where `empty(⊥) = ⊥` forces `cond(⊥, …) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L306-L317
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L306-L317

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}
local notation "𝕥" => Example23.trueElt
local notation "𝕗" => Example23.falseElt

theorem Scott1980.Neighborhood.Exercise419.one_def_strBot (σ : Str) : oneMap.toElementMap (strBot σ) = oneDef (strBot σ) := by sorry
