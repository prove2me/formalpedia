-- Prove2me | Theorems.hex_10.hex_48.Thm_RMT_inner_randomMatrix_tail_of_norm_le_one
-- name    : RMT.inner_randomMatrix_tail_of_norm_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:13.383514+00:00
-- url     : https://prove2.me/theorems/1048e32e-3012-50a1-98d1-380bdd92195b
-- title:
--   RMT: inner random Matrix tail of norm le one
-- statement:
--   Fixed bilinear forms of a random matrix have the standard two-sided sub-Gaussian tail
--   when the test vectors lie in the Euclidean unit balls.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2205-L2216
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2205-L2216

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

theorem RMT.inner_randomMatrix_tail_of_norm_le_one {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (hK : 0 < K)
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hu : 0 < u) :
    (μ {ω | u ≤ |inner ℝ ((randomMatrix A ω).toEuclideanLin x) y|}).toReal ≤
      2 * exp (-u ^ 2 / (2 * K ^ 2)) := by sorry
