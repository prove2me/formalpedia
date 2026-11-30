-- Prove2me | solution 1 for Scott1980.Neighborhood.Example24.out_append_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:26:30.353191+00:00
-- url     : https://prove2.me/submissions/9ae9de6f-5080-4776-a680-10a20130a857

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Example24
theorem _root_.solution (τ : Str) : out ([false] ++ τ) = false :: out τ := rfl
end Scott1980.Neighborhood.Example24
