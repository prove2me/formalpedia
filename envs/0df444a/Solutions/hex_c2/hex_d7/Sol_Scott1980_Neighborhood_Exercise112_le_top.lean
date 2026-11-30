-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise112.le_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:05:20.53435+00:00
-- url     : https://prove2.me/submissions/2d2fcb54-6b34-4e4e-bc49-3ffd98e04ee7

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise112
theorem _root_.solution (x : neighborhoodSystem.Element) : x ≤ top :=
  fun _ hX => x.sub hX
end Scott1980.Neighborhood.Exercise112
