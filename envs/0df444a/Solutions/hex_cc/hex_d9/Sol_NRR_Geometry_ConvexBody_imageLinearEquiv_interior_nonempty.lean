-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.imageLinearEquiv_interior_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:36.667054+00:00
-- url     : https://prove2.me/submissions/c8352886-8d7c-4e14-a93b-fe875a72159a

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    (interior ((K.imageLinearEquiv e : ConvexBody F) : Set F)).Nonempty :=
  (K.imageLinearEquiv e).interior_nonempty
end NRR.Geometry.ConvexBody
