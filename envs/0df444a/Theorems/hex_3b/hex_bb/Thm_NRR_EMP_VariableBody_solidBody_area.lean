-- Prove2me | Theorems.hex_3b.hex_bb.Thm_NRR_EMP_VariableBody_solidBody_area
-- name    : NRR.EMP.VariableBody.solidBody_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:29:27.449046+00:00
-- url     : https://prove2.me/theorems/3bbbb7d7-7e1a-548a-9a0b-48c792db8b6e
-- title:
--   Variable Body: solid Body area
-- statement:
--   The Variable Body construction uses the solid Body area property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L78-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L78-L82

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody

theorem NRR.EMP.VariableBody.solidBody_area
    {K : Geometry.ConvexBody Plane} {A : ℝ}
    (hA : 0 < A) (C : BodySpace K A) :
    (solidBody hA C).area = C.body.area := by sorry

attribute [defeq] NRR.EMP.VariableBody.solidBody_area
