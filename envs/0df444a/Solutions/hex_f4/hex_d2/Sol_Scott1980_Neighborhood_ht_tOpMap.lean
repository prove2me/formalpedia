-- Prove2me | solution 1 for Scott1980.Neighborhood.ht_tOpMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:22:00.596426+00:00
-- url     : https://prove2.me/submissions/8f1b5a90-adf3-4b52-96c7-dede627c7895

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Theorems.hex_91.hex_95.Thm_Scott1980_Neighborhood_tOp_tOpMap
import Theorems.hex_15.hex_c1.Thm_Scott1980_Neighborhood_finitaryProjection_arrowComb


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (c : ApproximableMap U U) (hc : IsFinitaryProjection c) :
    ∀ a, IsFinitaryProjection a → IsFinitaryProjection (Exercise823.tOp (tOpMap c) a) := by
  intro a ha
  rw [tOp_tOpMap]
  exact finitaryProjection_arrowComb a c ha hc
end Scott1980.Neighborhood
