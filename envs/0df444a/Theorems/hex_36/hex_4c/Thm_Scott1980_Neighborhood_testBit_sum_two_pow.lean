-- Prove2me | Theorems.hex_36.hex_4c.Thm_Scott1980_Neighborhood_testBit_sum_two_pow
-- name    : Scott1980.Neighborhood.testBit_sum_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:36:51.751143+00:00
-- url     : https://prove2.me/theorems/364c9bb6-727f-4354-bd39-9ab64d7d0c93
-- title:
--   Neighborhood: test Bit sum two pow
-- statement:
--   **`(∑ j ∈ s, 2^j).testBit i ↔ i ∈ s`.** The general "read off a prescribed finite bit pattern"
--   fact behind `upsample` (`Exercise812.lean`) — isolated here for reuse.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L68-L69
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L68-L69

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.testBit_sum_two_pow {s : Finset ℕ} {i : ℕ} : (∑ j ∈ s, 2 ^ j).testBit i ↔ i ∈ s := by sorry
