-- Prove2me | Theorems.hex_18.hex_c2.Thm_Scott1980_Neighborhood_Exercise119_one_not_mem
-- name    : Scott1980.Neighborhood.Exercise119.one_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:16:12.141784+00:00
-- url     : https://prove2.me/theorems/18c2cf4d-fc93-53b6-af7b-532ea716778a
-- title:
--   Exercise119: one not mem
-- statement:
--   `{1}` is not a neighbourhood (it is neither `Δ`, `{0,1}`, nor `{1,2}`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise119.lean#L83-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise119.lean#L83-L91

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_2a.hex_6e.Def_Scott1980_Neighborhood_Exercise119
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise119
open Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise119.one_not_mem : ¬ mem ({1} : Set Tok) := by sorry
