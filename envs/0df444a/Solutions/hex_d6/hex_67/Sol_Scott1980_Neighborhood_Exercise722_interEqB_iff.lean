-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.interEqB_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:08.650445+00:00
-- url     : https://prove2.me/submissions/23c306e2-c7cd-4519-8c7e-3be94f0a521b

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Theorems.hex_15.hex_2c.Thm_Scott1980_Neighborhood_Exercise722_subsetB_iff

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (e1 e2 : SExpr) : interEqB e1 e2 = true ↔ denote e1 = denote e2 := by
  unfold interEqB
  rw [Bool.and_eq_true, subsetB_iff, subsetB_iff, ← Set.Subset.antisymm_iff]
end Scott1980.Neighborhood.Exercise722
