-- Prove2me | solution 2 for Scott1980.Neighborhood.mem_generator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:34.552483+00:00
-- url     : https://prove2.me/submissions/03ab52f2-1298-4c03-b23d-63777bdf66f3

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
theorem solution {i n : ℕ} : n ∈ generator i ↔ n.testBit i = true := by 
  exact Iff.rfl
