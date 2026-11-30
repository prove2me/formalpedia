-- Prove2me | Theorems.hex_29.hex_63.Thm_NRR_EMP_VariableBody_weightNormalized_iff_sum
-- name    : NRR.EMP.VariableBody.weightNormalized_iff_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:34:56.359845+00:00
-- url     : https://prove2.me/theorems/2963673f-76c8-55fd-b558-dd6a7c056393
-- title:
--   Variable Body: weight Normalized iff sum
-- statement:
--   The normalization predicate as vanishing of the weight sum.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L38-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L38-L41

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.weightNormalized_iff_sum
    (w : Fin n → ℝ) :
    EMP.WeightNormalized w ↔ ∑ i, w i = 0 := by sorry
