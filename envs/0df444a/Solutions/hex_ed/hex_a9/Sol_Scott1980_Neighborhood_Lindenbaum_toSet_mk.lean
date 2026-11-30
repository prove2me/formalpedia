-- Prove2me | solution 1 for Scott1980.Neighborhood.Lindenbaum.toSet_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:43:39.675393+00:00
-- url     : https://prove2.me/submissions/24453cbf-5419-45db-b4a9-87f60a5115fd

import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
namespace Lindenbaum
theorem _root_.solution (φ : Formula) :
    Lindenbaum.toSet ⟦φ⟧ = evalSet φ := rfl
end Lindenbaum
end Scott1980.Neighborhood
