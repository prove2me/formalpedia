-- Prove2me | solution 1 for Scott1980.Neighborhood.U_master_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:18:57.403162+00:00
-- url     : https://prove2.me/submissions/9161c7d3-e571-48d1-80ef-e3164f2e62a2

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_f4.hex_43.Def_Scott1980_Neighborhood_Exercise812g1a

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : U.master.Nonempty := ⟨0, by norm_num [U]⟩
end Scott1980.Neighborhood
