-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.specializes_iff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:24:04.919674+00:00
-- url     : https://prove2.me/submissions/51f96910-7cdb-411c-87b8-b14153e01e70

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
import Theorems.hex_06.hex_4d.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_iff_isOpen_imp
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (x y : V.Element) : y ⤳ x ↔ x ≤ y := by
  rw [specializes_iff_forall_open]
  exact (V.le_iff_isOpen_imp x y).symm
end Scott1980.Neighborhood.NeighborhoodSystem
