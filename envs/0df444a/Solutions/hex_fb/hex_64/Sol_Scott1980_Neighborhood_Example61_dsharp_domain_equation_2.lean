-- Prove2me | solution 2 for Scott1980.Neighborhood.Example61.dsharp_domain_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:04.100867+00:00
-- url     : https://prove2.me/submissions/2a071061-e3c7-4256-a9f8-5f50114bdae9

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_0b.hex_41.Def_Scott1980_Neighborhood_Example61

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
open Scott1980.Neighborhood.Example61
variable {α : Type*}
variable (D : NeighborhoodSystem α) (hD : ∀ X, D.mem X → X.Nonempty)
include hD
namespace Scott1980.Neighborhood.Example61
theorem _root_.solution :
    Dsharp D hD ≅ᴰ sum D (prod (Dsharp D hD) (Dsharp D hD)) hD (prod_dsharp_nonempty D hD) :=
  ⟨dsharpEquiv D hD⟩
end Scott1980.Neighborhood.Example61
