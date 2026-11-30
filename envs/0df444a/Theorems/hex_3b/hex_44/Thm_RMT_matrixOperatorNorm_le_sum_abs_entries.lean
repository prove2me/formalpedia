-- Prove2me | Theorems.hex_3b.hex_44.Thm_RMT_matrixOperatorNorm_le_sum_abs_entries
-- name    : RMT.matrixOperatorNorm_le_sum_abs_entries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:57:08.663439+00:00
-- url     : https://prove2.me/theorems/3b44fddd-025d-5c03-a8d7-7c2dfe656dcb
-- title:
--   RMT: matrix Operator Norm le sum abs entries
-- statement:
--   The RMT construction uses the matrix Operator Norm le sum abs entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1622-L1650
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1622-L1650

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

theorem RMT.matrixOperatorNorm_le_sum_abs_entries {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixOperatorNorm A ≤ ∑ p : Fin m × Fin n, |A p.1 p.2| := by sorry
