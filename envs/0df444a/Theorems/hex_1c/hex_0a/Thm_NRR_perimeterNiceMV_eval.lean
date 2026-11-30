-- Prove2me | Theorems.hex_1c.hex_0a.Thm_NRR_perimeterNiceMV_eval
-- name    : NRR.perimeterNiceMV_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:00.499007+00:00
-- url     : https://prove2.me/theorems/1c0a9671-a086-5d06-a9d8-21ac9100b91f
-- title:
--   NRR: perimeter Nice MV eval
-- statement:
--   The NRR construction uses the perimeter Nice MV eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/PerimeterObservable.lean#L83-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/PerimeterObservable.lean#L83-L86

import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_2e.hex_ab.Def_NRR_Multivalued_PerimeterObservable
set_option autoImplicit true
open NRR.Geometry
open NRR
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.perimeterNiceMV_eval
    (hA : 0 < A) (C : BodySpace K A) (t : SignedInterval) :
    (perimeterNiceMV K A hA).eval C t =
      (t : ℝ) - normalizedPerimeter K A hA C := by sorry

attribute [defeq] NRR.perimeterNiceMV_eval
