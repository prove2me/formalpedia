-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise414.gfpSet_greatest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:31:52.586189+00:00
-- url     : https://prove2.me/submissions/1816560c-13e1-4245-b5df-0acf9d679f52

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Theorems.hex_21.hex_e1.Thm_Scott1980_Neighborhood_Exercise414_subset_gfpSet

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}
namespace Scott1980.Neighborhood.Exercise414
theorem _root_.solution (f : Set A → Set A) {y : Set A} (hy : f y = y) :
    y ⊆ gfpSet f := subset_gfpSet f (le_of_eq hy.symm)
end Scott1980.Neighborhood.Exercise414
