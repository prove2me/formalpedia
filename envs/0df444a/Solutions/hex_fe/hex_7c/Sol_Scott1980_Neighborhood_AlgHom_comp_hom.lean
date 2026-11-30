-- Prove2me | solution 1 for Scott1980.Neighborhood.AlgHom.comp_hom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:46:02.037606+00:00
-- url     : https://prove2.me/submissions/a9936e0c-a1f4-4ff4-96f4-d7c3b3d35385

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v w
variable {Obj : Type u} [Category Obj]
variable {T : Endofunctor Obj}
open Scott1980.Neighborhood.AlgHom
namespace Scott1980.Neighborhood.AlgHom
theorem _root_.solution {A B C : TAlgebra T} (β : AlgHom B C) (α : AlgHom A B) :
    (β.comp α).hom = β.hom ⊚ α.hom := rfl
end Scott1980.Neighborhood.AlgHom
