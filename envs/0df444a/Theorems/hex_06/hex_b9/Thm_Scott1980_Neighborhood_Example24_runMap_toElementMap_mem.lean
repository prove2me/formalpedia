-- Prove2me | Theorems.hex_06.hex_b9.Thm_Scott1980_Neighborhood_Example24_runMap_toElementMap_mem
-- name    : Scott1980.Neighborhood.Example24.runMap_toElementMap_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:20.57156+00:00
-- url     : https://prove2.me/theorems/06b99993-2473-4d86-bfdf-31334e284702
-- title:
--   Example24: run Map to Element Map mem
-- statement:
--   **`runMap`'s elementwise value, read off cone-by-cone.** `g(x).mem Y` iff *some* cone
--   `σΣ* ∈ x` already witnesses `Y ∈ B` and `(out σ)Σ* ⊆ Y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L154-L161
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L154-L161

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.runMap_toElementMap_mem (x : B.Element) (Y : Set Str) :
    (runMap.toElementMap x).mem Y ↔ ∃ τ, x.mem (cone τ) ∧ B.mem Y ∧ cone (out τ) ⊆ Y := by sorry
