-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise515.arden
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:41:42.745132+00:00
-- url     : https://prove2.me/submissions/8d94f28c-d2a0-43d1-9c24-929f76c7a805

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
import Theorems.hex_d5.hex_79.Thm_Scott1980_Neighborhood_Exercise515_star_mul_isFixed
import Theorems.hex_06.hex_8e.Thm_Scott1980_Neighborhood_Exercise515_star_mul_subset_prefixed
import Theorems.hex_63.hex_da.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_least


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise515
theorem _root_.solution (z v : Set S) : lfpSet (G z v) = star z * v := by
  apply Set.Subset.antisymm
  · exact lfpSet_least (G z v) (star_mul_isFixed z v)
  · intro s hs x hx
    exact star_mul_subset_prefixed z v x hx hs
end Scott1980.Neighborhood.Exercise515
