-- Prove2me | Theorems.hex_30.hex_44.Thm_RMT_operatorNorm_one_eq_of_pos
-- name    : RMT.operatorNorm_one_eq_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:27.955082+00:00
-- url     : https://prove2.me/theorems/30440177-8e1c-542b-a018-aaf971fd0988
-- title:
--   RMT: operator Norm one eq of pos
-- statement:
--   The RMT construction uses the operator Norm one eq of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1821-L1823
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1821-L1823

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

theorem RMT.operatorNorm_one_eq_of_pos {n : ℕ} (hn : 0 < n) :
    HansonWright.operatorNorm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by sorry
