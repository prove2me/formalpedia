-- Prove2me | Theorems.hex_08.hex_d0.Thm_NRR_BodySpace_full_body_carrier
-- name    : NRR.BodySpace.full_body_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:45:12.659443+00:00
-- url     : https://prove2.me/theorems/08d00a99-5498-49f3-9436-7f738538ccb5
-- title:
--   Body Space: full body carrier
-- statement:
--   The Body Space construction uses the full body carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean#L34-L36
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean#L34-L36

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody
set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace

theorem NRR.BodySpace.full_body_carrier (K : Geometry.ConvexBody Plane) :
    ((full K).body : Set Plane) = (K : Set Plane) := by sorry

attribute [defeq] NRR.BodySpace.full_body_carrier
