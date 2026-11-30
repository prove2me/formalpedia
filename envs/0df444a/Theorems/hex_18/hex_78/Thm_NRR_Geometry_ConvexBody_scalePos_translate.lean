-- Prove2me | Theorems.hex_18.hex_78.Thm_NRR_Geometry_ConvexBody_scalePos_translate
-- name    : NRR.Geometry.ConvexBody.scalePos_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:59:38.26765+00:00
-- url     : https://prove2.me/theorems/18788bbb-8643-5def-93fc-384cc058bc0b
-- title:
--   Convex Body: scale Pos translate
-- statement:
--   The Convex Body construction uses the scale Pos translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L131-L136
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L131-L136

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem NRR.Geometry.ConvexBody.scalePos_translate (K : ConvexBody E) {r : ℝ} (hr : 0 < r) (v : E) :
    (K.translate v).scalePos r hr = (K.scalePos r hr).translate (r • v) := by sorry
