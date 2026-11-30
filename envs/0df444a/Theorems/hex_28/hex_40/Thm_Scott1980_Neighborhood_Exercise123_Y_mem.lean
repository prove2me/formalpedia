-- Prove2me | Theorems.hex_28.hex_40.Thm_Scott1980_Neighborhood_Exercise123_Y_mem
-- name    : Scott1980.Neighborhood.Exercise123.Y_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:21.070414+00:00
-- url     : https://prove2.me/theorems/28401ae9-9230-59cf-bf3b-eef3f525a27a
-- title:
--   Exercise123: Y mem
-- statement:
--   Each `Yₙ` is a neighbourhood.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean#L132-L139
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean#L132-L139

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_59.Def_Scott1980_Neighborhood_Exercise123
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise123
open NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α) (enum : ℕ → Set α) [DecidablePred V.mem]
variable (henum : ∀ n, V.mem (enum n))
include henum

theorem Scott1980.Neighborhood.Exercise123.Y_mem : ∀ n, V.mem (Y V enum n) := by sorry
