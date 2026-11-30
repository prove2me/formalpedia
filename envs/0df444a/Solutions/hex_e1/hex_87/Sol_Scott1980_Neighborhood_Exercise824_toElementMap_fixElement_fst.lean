-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise824.toElementMap_fixElement_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:26:31.775541+00:00
-- url     : https://prove2.me/submissions/25cb5e5e-ce7f-402a-9bce-30691ce3db8f

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_6e.hex_51.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_fixElement
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) :
    s.toElementMap (paired s t).fixElement = (paired s t).fixElement.fst := by
  have h : (paired s t).toElementMap (paired s t).fixElement = (paired s t).fixElement :=
    toElementMap_fixElement (paired s t)
  rw [toElementMap_paired] at h
  have h' := congrArg NeighborhoodSystem.Element.fst h
  rwa [fst_pair] at h'
end Scott1980.Neighborhood.Exercise824
