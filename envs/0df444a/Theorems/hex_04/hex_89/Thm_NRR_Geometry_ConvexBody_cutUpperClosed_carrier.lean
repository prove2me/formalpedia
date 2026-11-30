-- Prove2me | Theorems.hex_04.hex_89.Thm_NRR_Geometry_ConvexBody_cutUpperClosed_carrier
-- name    : NRR.Geometry.ConvexBody.cutUpperClosed_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:06.138739+00:00
-- url     : https://prove2.me/theorems/04897c69-0837-477d-af39-397a96e8d168
-- title:
--   Convex Body: cut Upper Closed carrier
-- statement:
--   The Convex Body construction uses the cut Upper Closed carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/HalfspaceCut.lean#L146-L150
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/HalfspaceCut.lean#L146-L150

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.cutUpperClosed_carrier
    (K : ConvexBody E) (u : E) (t : ℝ)
    (hInt : (interior ((K : Set E) ∩ upperClosedHalfspace u t)).Nonempty) :
    (K.cutUpperClosed u t hInt : Set E) =
      (K : Set E) ∩ upperClosedHalfspace u t := by sorry

attribute [defeq] NRR.Geometry.ConvexBody.cutUpperClosed_carrier
