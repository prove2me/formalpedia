-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise515.park_solves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:58.242127+00:00
-- url     : https://prove2.me/submissions/1a44ba88-0158-437f-a3ff-5260b574171c

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
import Theorems.hex_1d.hex_33.Thm_Scott1980_Neighborhood_Exercise515_parkX_eq
import Theorems.hex_26.hex_82.Thm_Scott1980_Neighborhood_Exercise515_parkY_eq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise515
theorem _root_.solution (a b c d : Set S) :
    parkX a b c d = a * parkX a b c d ∪ b * parkY a b c d ∪ c ∧
      parkY a b c d = b * parkX a b c d ∪ a * parkY a b c d ∪ d :=
  ⟨parkX_eq a b c d, parkY_eq a b c d⟩
end Scott1980.Neighborhood.Exercise515
