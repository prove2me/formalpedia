-- Prove2me | Theorems.hex_0e.hex_56.Thm_Scott1980_Neighborhood_Exercise317_gf_eq_id
-- name    : Scott1980.Neighborhood.Exercise317.gf_eq_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:42:46.165656+00:00
-- url     : https://prove2.me/theorems/0e56bbe1-9086-5bfd-a630-ccc68c1a96cf
-- title:
--   Exercise317: gf eq id
-- statement:
--   **Exercise 3.17 — `g` is a retraction of `f`.** `g ∘ f = I_B`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise317.lean#L198-L213
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise317.lean#L198-L213

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_70.hex_50.Def_Scott1980_Neighborhood_Exercise317
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise317
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise317.gf_eq_id : g.comp f = idMap B := by sorry
