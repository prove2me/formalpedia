-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise326.cond_rel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:47:56.62302+00:00
-- url     : https://prove2.me/submissions/5ef17701-e92e-4665-b7be-dd4bd597f982

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*}
variable (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.Exercise326
theorem _root_.solution {W : Set (Example12.Token ⊕ (α ⊕ α))} {Z : Set α} :
    (cond V).rel W Z ↔ (prod TD (prod V V)).mem W ∧ V.mem Z ∧ condGuard V W Z := Iff.rfl
end Scott1980.Neighborhood.Exercise326
