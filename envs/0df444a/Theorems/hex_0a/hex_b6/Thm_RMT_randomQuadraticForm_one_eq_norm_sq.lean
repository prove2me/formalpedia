-- Prove2me | Theorems.hex_0a.hex_b6.Thm_RMT_randomQuadraticForm_one_eq_norm_sq
-- name    : RMT.randomQuadraticForm_one_eq_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:36.51985+00:00
-- url     : https://prove2.me/theorems/0ab61a9c-2851-555f-902c-4ecec25808a7
-- title:
--   RMT: random Quadratic Form one eq norm sq
-- statement:
--   The RMT construction uses the random Quadratic Form one eq norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1739-L1744
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1739-L1744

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

theorem RMT.randomQuadraticForm_one_eq_norm_sq {n : ℕ}
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    HansonWright.randomQuadraticForm (1 : Matrix (Fin n) (Fin n) ℝ) X ω =
      ‖HansonWright.randomVector X ω‖ ^ 2 := by sorry
