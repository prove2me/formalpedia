-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise515.sunion_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:42:56.13755+00:00
-- url     : https://prove2.me/submissions/b276c427-bccb-468c-b2ff-687d45343482

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem solution (a b c : Set S) : (a ∪ b) * c = a * c ∪ b * c := by
  exact Set.union_mul

