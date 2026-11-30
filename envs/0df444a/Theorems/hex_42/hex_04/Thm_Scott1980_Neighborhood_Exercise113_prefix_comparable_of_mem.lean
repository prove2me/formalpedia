-- Prove2me | Theorems.hex_42.hex_04.Thm_Scott1980_Neighborhood_Exercise113_prefix_comparable_of_mem
-- name    : Scott1980.Neighborhood.Exercise113.prefix_comparable_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:04:59.844952+00:00
-- url     : https://prove2.me/theorems/4204f4db-96cb-5a82-a228-f38874e2bb2b
-- title:
--   Exercise113: prefix comparable of mem
-- statement:
--   Two neighbourhoods present in a common element of `|B|` have comparable generating prefixes
--   (their cones cannot be disjoint, since the intersection is a nonempty cone).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise113.lean#L85-L95
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise113.lean#L85-L95

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
import Mathlib.Tactic
import Definitions.hex_49.hex_84.Def_Scott1980_Neighborhood_Exercise113
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise113
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise113.prefix_comparable_of_mem {σ τ : Str} (y : B.Element)
    (hσ : y.mem (cone σ)) (hτ : y.mem (cone τ)) : σ <+: τ ∨ τ <+: σ := by sorry
