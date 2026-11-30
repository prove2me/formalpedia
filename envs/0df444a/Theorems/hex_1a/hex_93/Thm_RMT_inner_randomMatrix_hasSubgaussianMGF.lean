-- Prove2me | Theorems.hex_1a.hex_93.Thm_RMT_inner_randomMatrix_hasSubgaussianMGF
-- name    : RMT.inner_randomMatrix_hasSubgaussianMGF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:09.209839+00:00
-- url     : https://prove2.me/theorems/1a931a9a-33d7-5c19-b961-4d52c07be6f1
-- title:
--   RMT: inner random Matrix has Subgaussian MGF
-- statement:
--   Fixed bilinear forms of independent entrywise sub-Gaussian random matrices are
--   sub-Gaussian with variance proxy `K² ‖x‖² ‖y‖²`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2109-L2125
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2109-L2125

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

theorem RMT.inner_randomMatrix_hasSubgaussianMGF {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasSubgaussianMGF
      (fun ω => inner ℝ ((randomMatrix A ω).toEuclideanLin x) y)
      ⟨K ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2,
        mul_nonneg (mul_nonneg (sq_nonneg K) (sq_nonneg ‖x‖)) (sq_nonneg ‖y‖)⟩ μ := by sorry
