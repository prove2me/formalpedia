-- Prove2me | Theorems.hex_28.hex_57.Thm_RMT_entry_hasSubgaussianMGF_two_mul_max
-- name    : RMT.entry_hasSubgaussianMGF_two_mul_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:47.474783+00:00
-- url     : https://prove2.me/theorems/28575c60-4377-5cc8-b46f-7487860dd176
-- title:
--   RMT: entry has Subgaussian MGF two mul max
-- statement:
--   If `K` is the maximum entrywise ψ₂ scale, then each entry has an MGF sub-Gaussian
--   certificate at the slightly larger scale `2K`. The factor `2` is the standard margin for
--   turning the infimum defining `subGaussianPsi2Norm` into a strict admissible bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1472-L1484
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1472-L1484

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

theorem RMT.entry_hasSubgaussianMGF_two_mul_max {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (hK_def : K = maxMatrixEntrySubGaussianPsi2Norm A μ) (hK : 0 < K)
    (hfinite : ∀ i j, HasFiniteSubGaussianPsi2Norm (A i j) μ)
    (i : Fin m) (j : Fin n) :
    HasSubgaussianMGF (A i j) ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ := by sorry
