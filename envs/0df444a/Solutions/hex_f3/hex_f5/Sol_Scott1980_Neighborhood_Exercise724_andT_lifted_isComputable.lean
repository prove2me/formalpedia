-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise724.andT_lifted_isComputable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:39.883485+00:00
-- url     : https://prove2.me/submissions/1fac6155-6b3e-415a-b347-c1e8860113e7

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Theorems.hex_db.hex_ef.Thm_Scott1980_Neighborhood_Exercise724_andT_isComputable
import Theorems.hex_6e.hex_e1.Thm_Scott1980_Neighborhood_Exercise724_pointwiseBin_isComputable

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)
variable {β γ δ : Type*}
namespace Scott1980.Neighborhood.Exercise724
theorem _root_.solution :
    IsComputableMap (prodPresentation LTpres LTpres) LTpres (pointwiseBin andT) :=
  pointwiseBin_isComputable LTdata LTdata LTdata andT_isComputable
end Scott1980.Neighborhood.Exercise724
