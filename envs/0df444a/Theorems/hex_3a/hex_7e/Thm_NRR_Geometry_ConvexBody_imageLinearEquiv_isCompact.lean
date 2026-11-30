-- Prove2me | Theorems.hex_3a.hex_7e.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_isCompact
-- name    : NRR.Geometry.ConvexBody.imageLinearEquiv_isCompact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:59:40.684965+00:00
-- url     : https://prove2.me/theorems/3a7eaa9f-88a1-5bef-9983-99c3293e6d2f
-- title:
--   Convex Body: image Linear Equiv is Compact
-- statement:
--   Compactness of a linear-equivalence image.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L105-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L105-L107

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.imageLinearEquiv_isCompact (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    IsCompact ((K.imageLinearEquiv e : ConvexBody F) : Set F) := by sorry
