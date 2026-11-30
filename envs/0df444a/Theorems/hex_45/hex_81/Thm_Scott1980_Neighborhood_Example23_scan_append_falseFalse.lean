-- Prove2me | Theorems.hex_45.hex_81.Thm_Scott1980_Neighborhood_Example23_scan_append_falseFalse
-- name    : Scott1980.Neighborhood.Example23.scan_append_falseFalse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:36:07.337761+00:00
-- url     : https://prove2.me/theorems/4581754b-961f-56fd-8ebc-f60db0c84275
-- title:
--   Example23: scan append false False
-- statement:
--   **Two leading `0`'s cancel.** `scan([0,0]++τ) = scan τ`: reading two extra zeros flips the
--   parity twice, i.e. not at all (`Bool.not_not`). (Exercise 2.16's third equation, at the token
--   level — the recursive step behind the uniqueness argument for the parity map.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L102-L106
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L102-L106

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example23.scan_append_falseFalse (τ : Str) : scan ([false, false] ++ τ) = scan τ := by sorry
