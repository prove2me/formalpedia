-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise515.star_mul_isFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:37:26.409164+00:00
-- url     : https://prove2.me/submissions/fe8cd868-cd2f-4aa9-bff6-54f0ce8b6425

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
import Theorems.hex_1c.hex_d8.Thm_Scott1980_Neighborhood_Exercise515_smul_assoc
import Theorems.hex_cf.hex_83.Thm_Scott1980_Neighborhood_Exercise515_sunion_mul
import Theorems.hex_4d.hex_bc.Thm_Scott1980_Neighborhood_Exercise515_star_eq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise515
theorem _root_.solution (z v : Set S) : z * (star z * v) ∪ v = star z * v := by
  conv_rhs => rw [star_eq z]
  rw [sunion_mul, one_mul, smul_assoc]
  exact Set.union_comm _ _
end Scott1980.Neighborhood.Exercise515
