-- Prove2me | Theorems.hex_39.hex_06.Thm_NRR_EMP_VariableBody_abs_weight_le
-- name    : NRR.EMP.VariableBody.abs_weight_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:33:21.173079+00:00
-- url     : https://prove2.me/theorems/3906c533-4876-5f8f-876a-a82989f5063a
-- title:
--   Variable Body: abs weight le
-- statement:
--   **Coordinate bound for a normalized equal-area weight.** Each coordinate of a normalized
--   equal-area weight satisfies `|w i| ≤ weightBound K sites`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean#L111-L130
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean#L111-L130

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.EMP.VariableBody.abs_weight_le
    (sites : SiteFamily X n)
    (hA : 0 < A) (hn : 0 < n)
    {C : BodySpace K A} {x : X} {w : Fin n → ℝ}
    (hw : IsNormalizedEqualAreaWeight hA C (sites x) w)
    (i : Fin n) :
    |w i| ≤ weightBound K sites := by sorry
