-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.continuousOn_widthFunction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:02:28.532921+00:00
-- url     : https://prove2.me/submissions/a7ae0dc8-065d-4436-80e8-4dc26ab08cf8

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Theorems.hex_12.hex_07.Thm_NRR_Geometry_ConvexBody_continuous_widthFunction

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) (s : Set E) :
    ContinuousOn (fun u : E => widthFunction K u) s :=
  K.continuous_widthFunction.continuousOn
end NRR.Geometry.ConvexBody
