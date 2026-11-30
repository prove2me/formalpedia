-- Prove2me | Theorems.hex_47.hex_e6.Thm_Scott1980_Neighborhood_Example24_eq_runMap_of_satisfies
-- name    : Scott1980.Neighborhood.Example24.eq_runMap_of_satisfies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:18:16.318668+00:00
-- url     : https://prove2.me/theorems/47e6a4a0-3eb2-5bec-8952-5488e1675b34
-- title:
--   Example24: eq run Map of satisfies
-- statement:
--   **Exercise 2.17, second half.** `runMap` is the *unique* approximable map `B → B` satisfying
--   `g(0x) = 0g(x)`, `g(11x) = g(1x)`, `g(10x) = 0x`, `g(1) = ⊥`. Every neighbourhood of `B` is a cone
--   (`memB_cone`), so `ApproximableMap.ext` reduces `g = runMap` to matching relations on cones, which
--   is exactly `key` read through `rel_iff_mem_principal`/`runMap_rel_cone`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L296-L307
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L296-L307

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.eq_runMap_of_satisfies {g : ApproximableMap B B} (hg : SatisfiesRunEquations g) :
    g = runMap := by sorry
