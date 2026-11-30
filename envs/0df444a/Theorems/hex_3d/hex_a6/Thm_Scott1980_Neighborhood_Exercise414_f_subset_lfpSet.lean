-- Prove2me | Theorems.hex_3d.hex_a6.Thm_Scott1980_Neighborhood_Exercise414_f_subset_lfpSet
-- name    : Scott1980.Neighborhood.Exercise414.f_subset_lfpSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:24:10.122621+00:00
-- url     : https://prove2.me/theorems/3da67b42-dcd8-467c-b39c-ed91401e7404
-- title:
--   Exercise414: f subset lfp Set
-- statement:
--   `f (lfpSet f) ⊆ lfpSet f`: it is a pre-fixed point.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L78-L81
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L78-L81

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}

theorem Scott1980.Neighborhood.Exercise414.f_subset_lfpSet (f : Set A → Set A) (hf : Monotone f) :
    f (lfpSet f) ⊆ lfpSet f := by sorry
