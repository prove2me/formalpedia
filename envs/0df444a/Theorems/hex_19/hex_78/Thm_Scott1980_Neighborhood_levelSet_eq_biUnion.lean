-- Prove2me | Theorems.hex_19.hex_78.Thm_Scott1980_Neighborhood_levelSet_eq_biUnion
-- name    : Scott1980.Neighborhood.levelSet_eq_biUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:31:09.736931+00:00
-- url     : https://prove2.me/theorems/1978f879-7215-4b0e-996b-91fdff3efdf2
-- title:
--   Neighborhood: level Set eq bi Union
-- statement:
--   `levelSet k m` is exactly the union of `affine k ℓ` over `ℓ` with `m.testBit ℓ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L155-L162
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L155-L162

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.levelSet_eq_biUnion (k m : ℕ) :
    levelSet k m = ⋃ ℓ ∈ (Finset.range (2 ^ k)).filter (fun ℓ => m.testBit ℓ), affine k ℓ := by sorry
