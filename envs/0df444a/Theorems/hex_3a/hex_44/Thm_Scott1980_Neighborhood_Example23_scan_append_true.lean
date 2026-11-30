-- Prove2me | Theorems.hex_3a.hex_44.Thm_Scott1980_Neighborhood_Example23_scan_append_true
-- name    : Scott1980.Neighborhood.Example23.scan_append_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:34:02.301185+00:00
-- url     : https://prove2.me/theorems/3a44e151-e8c2-514c-ad37-b5f9b9fab4d2
-- title:
--   Example23: scan append true
-- statement:
--   **A leading `1` always commits to `true`, whatever follows.** `scan([1]++τ) = true`, for
--   *every* tail `τ`. (Exercise 2.16's first equation, at the token level.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L90-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L90-L91

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example23.scan_append_true (τ : Str) : scan ([true] ++ τ) = some true := by sorry
