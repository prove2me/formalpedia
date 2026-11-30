-- Prove2me | Theorems.hex_3a.hex_33.Thm_NRR_Geometry_ConvexBody_mem_cutUpperClosed
-- name    : NRR.Geometry.ConvexBody.mem_cutUpperClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:01.11694+00:00
-- url     : https://prove2.me/theorems/3a3302d7-f880-523c-b173-20f7fcd78962
-- title:
--   Convex Body: mem cut Upper Closed
-- statement:
--   The Convex Body construction uses the mem cut Upper Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/HalfspaceCut.lean#L158-L162
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/HalfspaceCut.lean#L158-L162

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.mem_cutUpperClosed
    (K : ConvexBody E) (u : E) (t : ℝ)
    (hInt : (interior ((K : Set E) ∩ upperClosedHalfspace u t)).Nonempty) (x : E) :
    x ∈ (K.cutUpperClosed u t hInt : Set E) ↔
      x ∈ (K : Set E) ∧ t ≤ inner ℝ u x := by sorry
