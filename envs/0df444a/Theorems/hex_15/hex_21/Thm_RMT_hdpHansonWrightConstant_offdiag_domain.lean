-- Prove2me | Theorems.hex_15.hex_21.Thm_RMT_hdpHansonWrightConstant_offdiag_domain
-- name    : RMT.hdpHansonWrightConstant_offdiag_domain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:37.716126+00:00
-- url     : https://prove2.me/theorems/15210958-1169-54e2-a1e5-a6196aa11508
-- title:
--   RMT: hdp Hanson Wright Constant offdiag domain
-- statement:
--   The RMT construction uses the hdp Hanson Wright Constant offdiag domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1856-L1872
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1856-L1872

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

theorem RMT.hdpHansonWrightConstant_offdiag_domain :
    16 * exp 1 ≤ hdpHansonWrightConstant ^ 2 := by sorry
