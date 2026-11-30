-- Prove2me | Theorems.hex_35.hex_a0.Thm_RMT_avg_row_column_norm_le_matrixOperatorNorm
-- name    : RMT.avg_row_column_norm_le_matrixOperatorNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:33.08523+00:00
-- url     : https://prove2.me/theorems/35a002b6-926f-5783-a064-64a06ac5ea68
-- title:
--   RMT: avg row column norm le matrix Operator Norm
-- statement:
--   The RMT construction uses the avg row column norm le matrix Operator Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1698-L1703
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1698-L1703

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.avg_row_column_norm_le_matrixOperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (‖matrixRowVector A i‖ + ‖matrixColumnVector A j‖) / 2 ≤ matrixOperatorNorm A := by sorry
