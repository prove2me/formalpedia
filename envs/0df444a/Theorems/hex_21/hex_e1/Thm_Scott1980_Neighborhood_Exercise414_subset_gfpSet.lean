-- Prove2me | Theorems.hex_21.hex_e1.Thm_Scott1980_Neighborhood_Exercise414_subset_gfpSet
-- name    : Scott1980.Neighborhood.Exercise414.subset_gfpSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:22:10.604035+00:00
-- url     : https://prove2.me/theorems/21e1bf2d-5be4-59d6-8b57-e25b42b75e3b
-- title:
--   Exercise414: subset gfp Set
-- statement:
--   Every post-fixed point `x ⊆ f(x)` is contained in `gfpSet f`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L46-L47
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L46-L47

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}

theorem Scott1980.Neighborhood.Exercise414.subset_gfpSet (f : Set A → Set A) {x : Set A} (hx : x ⊆ f x) : x ⊆ gfpSet f := by sorry
