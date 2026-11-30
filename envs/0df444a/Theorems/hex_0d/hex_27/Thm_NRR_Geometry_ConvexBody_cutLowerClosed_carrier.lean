-- Prove2me | Theorems.hex_0d.hex_27.Thm_NRR_Geometry_ConvexBody_cutLowerClosed_carrier
-- name    : NRR.Geometry.ConvexBody.cutLowerClosed_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:46:05.339597+00:00
-- url     : https://prove2.me/theorems/0d27b372-f9f0-4928-9dc9-3ee77678318a
-- title:
--   Convex Body: cut Lower Closed carrier
-- statement:
--   The Convex Body construction uses the cut Lower Closed carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/HalfspaceCut.lean#L140-L144
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/HalfspaceCut.lean#L140-L144

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.cutLowerClosed_carrier
    (K : ConvexBody E) (u : E) (t : ℝ)
    (hInt : (interior ((K : Set E) ∩ lowerClosedHalfspace u t)).Nonempty) :
    (K.cutLowerClosed u t hInt : Set E) =
      (K : Set E) ∩ lowerClosedHalfspace u t := by sorry

attribute [defeq] NRR.Geometry.ConvexBody.cutLowerClosed_carrier
