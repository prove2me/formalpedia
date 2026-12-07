-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise722.repeatWord_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:46.162482+00:00
-- url     : https://prove2.me/submissions/f7382117-7ff3-4adc-8ce2-1f41fa1c529a

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap
theorem solution (w : List Bool) (n : ℕ) :
    repeatWord w (n + 1) = w ++ repeatWord w n := by 
  rfl
