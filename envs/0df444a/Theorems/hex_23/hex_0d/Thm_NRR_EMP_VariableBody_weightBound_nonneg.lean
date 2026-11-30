-- Prove2me | Theorems.hex_23.hex_0d.Thm_NRR_EMP_VariableBody_weightBound_nonneg
-- name    : NRR.EMP.VariableBody.weightBound_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:35:21.52242+00:00
-- url     : https://prove2.me/theorems/230dc68a-ab11-5053-9d1e-3d04d64eb753
-- title:
--   Variable Body: weight Bound nonneg
-- statement:
--   The Variable Body construction uses the weight Bound nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean#L42-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean#L42-L47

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

theorem NRR.EMP.VariableBody.weightBound_nonneg
    (K : Geometry.ConvexBody Plane)
    (sites : SiteFamily X n) :
    0 ≤ weightBound K sites := by sorry
