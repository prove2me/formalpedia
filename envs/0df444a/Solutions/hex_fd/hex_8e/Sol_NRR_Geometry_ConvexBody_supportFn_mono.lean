-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFn_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:44.323197+00:00
-- url     : https://prove2.me/submissions/e7ace8c8-7904-4082-b05a-17fd29357a52

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Theorems.hex_52.hex_6b.Thm_NRR_Geometry_ConvexBody_supportFunction_mono


set_option autoImplicit true
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution {K L : ConvexBody Plane} (h : (K : Set Plane) ⊆ (L : Set Plane))
    (u : Plane) :
    K.supportFn u ≤ L.supportFn u :=
  supportFunction_mono h u
end NRR.Geometry.ConvexBody
