-- Prove2me | Theorems.hex_22.hex_0f.Thm_RMT_upperTriangleQuadraticForm_hasSubgaussianMGF_explicit
-- name    : RMT.upperTriangleQuadraticForm_hasSubgaussianMGF_explicit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:01.489551+00:00
-- url     : https://prove2.me/theorems/220fb0f7-0f64-5d41-ae12-ac9906fecf21
-- title:
--   RMT: upper Triangle Quadratic Form has Subgaussian MGF explicit
-- statement:
--   The RMT construction uses the upper Triangle Quadratic Form has Subgaussian MGF explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2038-L2064
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2038-L2064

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

theorem RMT.upperTriangleQuadraticForm_hasSubgaussianMGF_explicit {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (h_indep : iIndepFun (fun p : UpperTriangleIndex n => A p.val.1 p.val.2) μ)
    (hA_subG : ∀ p : UpperTriangleIndex n,
      HasSubgaussianMGF (A p.val.1 p.val.2) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasSubgaussianMGF
      (fun ω => ∑ p : UpperTriangleIndex n,
        upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω)
      (∑ p : UpperTriangleIndex n,
        Real.toNNReal (upperTriangleQuadraticCoeff x p ^ 2) *
          Real.toNNReal (K ^ 2)) μ := by sorry
