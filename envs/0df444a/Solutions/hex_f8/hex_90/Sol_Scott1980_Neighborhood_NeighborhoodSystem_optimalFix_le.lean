-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:18:42.379214+00:00
-- url     : https://prove2.me/submissions/6e041f8e-f3b5-4a4d-b5be-a9410d1bd492

import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
import Definitions.hex_8d.hex_b7.Def_Scott1980_Neighborhood_Exercise416
import Theorems.hex_69.hex_72.Thm_Scott1980_Neighborhood_NeighborhoodSystem_optimalFix_le_sInf
import Theorems.hex_57.hex_c3.Thm_Scott1980_Neighborhood_NeighborhoodSystem_sInf_le


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (f : V.Element → V.Element) (hf : Monotone f) (S : Set V.Element)
    (hS : S.Nonempty) (hfix : ∀ s ∈ S, f s = s) {s : V.Element} (hs : s ∈ S) :
    optimalFix f hf S hS hfix ≤ s :=
  le_trans (optimalFix_le_sInf f hf S hS hfix) (V.sInf_le S hS hs)
end Scott1980.Neighborhood.NeighborhoodSystem
