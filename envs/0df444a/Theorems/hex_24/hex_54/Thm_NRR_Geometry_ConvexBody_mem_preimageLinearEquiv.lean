-- Prove2me | Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
-- name    : NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:38.021123+00:00
-- url     : https://prove2.me/theorems/2454284d-aae8-480f-bb20-38904192d5ec
-- title:
--   Convex Body: mem preimage Linear Equiv
-- statement:
--   The Convex Body construction uses the mem preimage Linear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L95-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L95-L97

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.mem_preimageLinearEquiv (K : ConvexBody F) (e : E ≃L[ℝ] F) (x : E) :
    x ∈ (K.preimageLinearEquiv e : Set E) ↔ e x ∈ (K : Set F) := by sorry
