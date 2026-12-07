-- Prove2me | solution 2 for Scott1980.Neighborhood.Example23.scan_append_falseTrue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:16.780907+00:00
-- url     : https://prove2.me/submissions/e3b2feca-d99e-41b7-8771-8706ea542fb3

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
theorem solution (τ : Str) : scan ([false, true] ++ τ) = some false := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
