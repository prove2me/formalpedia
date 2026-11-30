-- Prove2me | Theorems.hex_00.hex_ec.Thm_NRR_EMP_VariableBody_normalizedWeightBox_coe
-- name    : NRR.EMP.VariableBody.normalizedWeightBox_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:41:32.930134+00:00
-- url     : https://prove2.me/theorems/00ec496b-e665-5379-a980-f5c7381fd51b
-- title:
--   Variable Body: normalized Weight Box coe
-- statement:
--   The Variable Body construction uses the normalized Weight Box coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L49-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L49-L54

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Definitions.hex_d2.hex_9e.Def_NRR_EMP_VariableBody_NormalizedWeightContinuity
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.EMP.VariableBody.normalizedWeightBox_coe
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (z : BodySpace K A × X) :
    (normalizedWeightBox sites hA hn z : Fin n → ℝ)
      = normalizedWeight hA hn z.1 (sites z.2) := by sorry

attribute [defeq] NRR.EMP.VariableBody.normalizedWeightBox_coe
