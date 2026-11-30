-- Prove2me | solution 1 for NRR.SolidConvexBody.area_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:11:03.49258+00:00
-- url     : https://prove2.me/submissions/b7ce1a89-736f-4052-8b10-c5a42a0611b0

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Theorems.hex_72.hex_1b.Thm_NRR_SolidConvexBody_area_pos_of_solid

set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.SolidConvexBody
namespace NRR.SolidConvexBody
theorem _root_.solution (K : SolidConvexBody) : 0 < K.toConvexBody.area :=
  K.area_pos_of_solid
end NRR.SolidConvexBody
