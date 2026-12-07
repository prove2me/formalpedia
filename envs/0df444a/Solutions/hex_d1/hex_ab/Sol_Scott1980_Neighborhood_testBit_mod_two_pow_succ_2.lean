-- Prove2me | solution 2 for Scott1980.Neighborhood.testBit_mod_two_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:02.671045+00:00
-- url     : https://prove2.me/submissions/41bfa9df-c0c9-4b6c-bf5f-55d5374f5b01

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
theorem solution (n i : ℕ) :
    (n % 2 ^ (i + 1)).testBit i = n.testBit i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
