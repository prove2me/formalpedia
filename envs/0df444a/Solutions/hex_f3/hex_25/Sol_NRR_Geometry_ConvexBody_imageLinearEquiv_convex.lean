-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.imageLinearEquiv_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:06.928427+00:00
-- url     : https://prove2.me/submissions/d6506157-1e36-4a6f-86fd-c041b8f6b59e

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    Convex ℝ ((K.imageLinearEquiv e : ConvexBody F) : Set F) :=
  (K.imageLinearEquiv e).convex
end NRR.Geometry.ConvexBody
