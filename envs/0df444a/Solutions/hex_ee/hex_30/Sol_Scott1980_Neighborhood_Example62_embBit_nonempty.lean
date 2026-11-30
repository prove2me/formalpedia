-- Prove2me | solution 1 for Scott1980.Neighborhood.Example62.embBit_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:42:25.663299+00:00
-- url     : https://prove2.me/submissions/9f2775d7-7e81-42a5-bfc4-d69b6a7bf3ba

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB
open Scott1980.Neighborhood.Example62
namespace Scott1980.Neighborhood.Example62
theorem _root_.solution {b : Bool} {X : Set Str} (hX : X.Nonempty) : (embBit b X).Nonempty := by
  obtain ⟨w', hw'⟩ := hX; exact ⟨b :: w', w', rfl, hw'⟩
end Scott1980.Neighborhood.Example62
