-- Prove2me | Theorems.hex_0e.hex_b6.Thm_RMT_exists_hasSubGaussianVectorPsi2Bound_lt
-- name    : RMT.exists_hasSubGaussianVectorPsi2Bound_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:14.024063+00:00
-- url     : https://prove2.me/theorems/0eb64fbd-a9da-5d35-a11c-046240fa7afc
-- title:
--   RMT: exists has Sub Gaussian Vector Psi2 Bound lt
-- statement:
--   The RMT construction uses the exists has Sub Gaussian Vector Psi2 Bound lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1351-L1361
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1351-L1361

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

theorem RMT.exists_hasSubGaussianVectorPsi2Bound_lt {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianVectorPsi2Norm X μ)
    (hR : subGaussianVectorPsi2Norm X μ < R) :
    ∃ K : ℝ, HasSubGaussianVectorPsi2Bound X μ K ∧ K < R := by sorry
