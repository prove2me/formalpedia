-- Prove2me | Theorems.hex_3b.hex_7e.Thm_RMT_hdpHansonWrightConstant_diag_quad
-- name    : RMT.hdpHansonWrightConstant_diag_quad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:30.798013+00:00
-- url     : https://prove2.me/theorems/3b7e4ed0-2583-593b-98fa-020cd88b5527
-- title:
--   RMT: hdp Hanson Wright Constant diag quad
-- statement:
--   The RMT construction uses the hdp Hanson Wright Constant diag quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1846-L1853
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1846-L1853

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

theorem RMT.hdpHansonWrightConstant_diag_quad :
    8 * exp 1 ^ 3 ≤ hdpHansonWrightConstant := by sorry
