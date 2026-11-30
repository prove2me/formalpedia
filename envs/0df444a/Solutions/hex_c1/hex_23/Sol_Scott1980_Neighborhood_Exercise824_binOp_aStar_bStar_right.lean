-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise824.binOp_aStar_bStar_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:27:37.022439+00:00
-- url     : https://prove2.me/submissions/fbef8b0f-bd16-4327-acef-e5131c44f219

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_3d.hex_e9.Thm_Scott1980_Neighborhood_Exercise824_toElementMap_fixElement_snd

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) :
    binOp t (aStar s t) (bStar s t) = bStar s t := by
  unfold binOp aStar bStar
  rw [toFilter_toApproxMap, toFilter_toApproxMap, pair_fst_snd, toElementMap_fixElement_snd]
end Scott1980.Neighborhood.Exercise824
