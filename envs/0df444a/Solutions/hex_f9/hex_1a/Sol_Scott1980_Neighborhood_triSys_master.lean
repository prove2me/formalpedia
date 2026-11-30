-- Prove2me | solution 1 for Scott1980.Neighborhood.triSys_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:13:37.522379+00:00
-- url     : https://prove2.me/submissions/a990a070-8d08-4bd9-a7ea-28fbb5500231

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118

set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
theorem _root_.solution : triSys.master = (Set.univ : Set (Fin 3)) := rfl
end Scott1980.Neighborhood
