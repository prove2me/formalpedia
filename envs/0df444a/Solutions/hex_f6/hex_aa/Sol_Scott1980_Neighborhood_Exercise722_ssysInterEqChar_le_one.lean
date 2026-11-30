-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.ssysInterEqChar_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:57.120275+00:00
-- url     : https://prove2.me/submissions/c6df37c8-01da-47f4-b17f-585ba2653b0a

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation
import Theorems.hex_76.hex_b5.Thm_Domain_Recursive_interEqChar_le_one


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (t : ℕ) : ssysInterEqChar t ≤ 1 := by
  unfold ssysInterEqChar
  exact Domain.Recursive.interEqChar_le_one _ _ _
end Scott1980.Neighborhood.Exercise722
