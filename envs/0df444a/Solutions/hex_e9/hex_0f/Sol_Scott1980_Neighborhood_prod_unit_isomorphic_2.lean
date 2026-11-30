-- Prove2me | solution 2 for Scott1980.Neighborhood.prod_unit_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:29:05.197157+00:00
-- url     : https://prove2.me/submissions/26417673-ccd3-4383-8b45-9d904dbceab6

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
namespace Scott1980.Neighborhood
theorem _root_.solution : prod V₀ unitSys ≅ᴰ V₀ := ⟨prodUnitD V₀⟩
end Scott1980.Neighborhood
