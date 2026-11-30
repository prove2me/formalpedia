-- Prove2me | Theorems.hex_47.hex_cc.Thm_RMT_frobeniusNorm_one_sq
-- name    : RMT.frobeniusNorm_one_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:55.997519+00:00
-- url     : https://prove2.me/theorems/47cc6593-43fa-5b28-a164-76826024f6b5
-- title:
--   RMT: frobenius Norm one sq
-- statement:
--   The RMT construction uses the frobenius Norm one sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1766-L1768
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1766-L1768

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

theorem RMT.frobeniusNorm_one_sq {n : ℕ} :
    HansonWright.frobeniusNorm (1 : Matrix (Fin n) (Fin n) ℝ) ^ 2 = n := by sorry
