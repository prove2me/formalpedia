-- Prove2me | Theorems.hex_18.hex_87.Thm_RMT_subGaussianVectorPsi2Norm_nonneg
-- name    : RMT.subGaussianVectorPsi2Norm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:13.04852+00:00
-- url     : https://prove2.me/theorems/1887ca56-07da-55d1-9f4e-08d0a67fa672
-- title:
--   RMT: sub Gaussian Vector Psi2 Norm nonneg
-- statement:
--   The RMT construction uses the sub Gaussian Vector Psi2 Norm nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1345-L1349
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1345-L1349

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

theorem RMT.subGaussianVectorPsi2Norm_nonneg {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    (hfin : HasFiniteSubGaussianVectorPsi2Norm X μ) :
    0 ≤ subGaussianVectorPsi2Norm X μ := by sorry
