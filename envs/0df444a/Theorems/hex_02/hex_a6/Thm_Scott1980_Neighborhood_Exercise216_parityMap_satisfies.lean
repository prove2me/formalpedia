-- Prove2me | Theorems.hex_02.hex_a6.Thm_Scott1980_Neighborhood_Exercise216_parityMap_satisfies
-- name    : Scott1980.Neighborhood.Exercise216.parityMap_satisfies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:13:28.776433+00:00
-- url     : https://prove2.me/theorems/02a64b1b-8c5e-543e-9455-4c7503513ae4
-- title:
--   Exercise216: parity Map satisfies
-- statement:
--   **`parityMap` satisfies its own defining equations.** Each is a direct instance of the
--   "shift formula" `Example23.parityMap_toElementMap_sigmaElt`, using that a leading `1` (resp. `01`,
--   `00`) fixes the scan of the concatenation `σ ++ τ` regardless of the tail `τ`
--   (`scan_append_true`/`scan_append_falseTrue`/`scan_append_falseFalse`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise216.lean#L84-L111
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise216.lean#L84-L111

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_02.hex_57.Def_Scott1980_Neighborhood_Exercise216
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise216
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise216.parityMap_satisfies : SatisfiesParityEquations Example23.parityMap := by sorry
