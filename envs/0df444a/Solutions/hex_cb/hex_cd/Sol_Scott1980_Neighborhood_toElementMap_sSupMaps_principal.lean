-- Prove2me | solution 1 for Scott1980.Neighborhood.toElementMap_sSupMaps_principal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:42:04.47416+00:00
-- url     : https://prove2.me/submissions/8d6cbce4-4dde-4efb-8c33-1099d852b37a

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Theorems.hex_93.hex_81.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_ofMono_principal


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {F : Set (ApproximableMap V₀ V₁)} (hF : PointwiseBounded F)
    {X : Set α} (hX : V₀.mem X) :
    (sSupMaps F hF).toElementMap (V₀.principal hX) = supOnPrincipal F hF X hX :=
  toElementMap_ofMono_principal _ (supOnPrincipal_mono F hF) X hX
end Scott1980.Neighborhood
