-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.dagger_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:57:14.872809+00:00
-- url     : https://prove2.me/submissions/d6ed533c-f6f5-4ffa-8cb0-e816353aa014

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120
import Mathlib.Tactic
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
import Theorems.hex_54.hex_7c.Thm_Scott1980_Neighborhood_NeighborhoodSystem_isomorphic_powerSystem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution : V ≅ᴰ V.dagger := V.isomorphic_powerSystem
end Scott1980.Neighborhood.NeighborhoodSystem
