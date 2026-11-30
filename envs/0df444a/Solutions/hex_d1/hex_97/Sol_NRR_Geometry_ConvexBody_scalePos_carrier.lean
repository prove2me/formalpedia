-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.scalePos_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:22.441225+00:00
-- url     : https://prove2.me/submissions/32ed0ada-d770-4df4-a156-251f4ddf47da

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) {r : ℝ} (hr : 0 < r) :
    (K.scalePos r hr : Set E) = (fun x => r • x) '' (K : Set E) := rfl
end NRR.Geometry.ConvexBody
