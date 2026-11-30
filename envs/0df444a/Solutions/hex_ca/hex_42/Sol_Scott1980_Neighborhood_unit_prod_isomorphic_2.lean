-- Prove2me | solution 2 for Scott1980.Neighborhood.unit_prod_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:29:07.122268+00:00
-- url     : https://prove2.me/submissions/e29483f5-6960-4208-92fe-46e488e757be

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
namespace Scott1980.Neighborhood
theorem _root_.solution : prod unitSys V₀ ≅ᴰ V₀ := ⟨unitProdD V₀⟩
end Scott1980.Neighborhood
