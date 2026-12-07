-- Prove2me | solution 2 for Scott1980.Neighborhood.Example24.out_append_trueTrue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:49.133018+00:00
-- url     : https://prove2.me/submissions/017263a1-3f43-45f0-8fa4-f5592dc07fe2

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
theorem solution (τ : Str) : out ([true, true] ++ τ) = out ([true] ++ τ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
