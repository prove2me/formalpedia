-- Prove2me | Theorems.hex_3f.hex_cc.Thm_NRR_BodySpace_full_body_area
-- name    : NRR.BodySpace.full_body_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:44:04.453207+00:00
-- url     : https://prove2.me/theorems/3fcca9bd-4c03-594e-aa33-3501a2eaabff
-- title:
--   Body Space: full body area
-- statement:
--   The Body Space construction uses the full body area property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean#L38-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean#L38-L40

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody
set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace

theorem NRR.BodySpace.full_body_area (K : Geometry.ConvexBody Plane) :
    (full K).body.area = K.area := by sorry

attribute [defeq] NRR.BodySpace.full_body_area
