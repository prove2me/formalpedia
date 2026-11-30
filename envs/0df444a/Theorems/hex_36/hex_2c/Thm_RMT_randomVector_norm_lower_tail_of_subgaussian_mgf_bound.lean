-- Prove2me | Theorems.hex_36.hex_2c.Thm_RMT_randomVector_norm_lower_tail_of_subgaussian_mgf_bound
-- name    : RMT.randomVector_norm_lower_tail_of_subgaussian_mgf_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:58.309268+00:00
-- url     : https://prove2.me/theorems/362c3aa1-0f8f-536a-8680-c42e54c84256
-- title:
--   RMT: random Vector norm lower tail of subgaussian mgf bound
-- statement:
--   The RMT construction uses the random Vector norm lower tail of subgaussian mgf bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2866-L2974
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2866-L2974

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

theorem RMT.randomVector_norm_lower_tail_of_subgaussian_mgf_bound {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {K : ℝ}
    (hK : 0 < K) (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ)
    (hsecond : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1) :
    ∀ t : ℝ, 0 < t →
      (μ {ω | √(n : ℝ) - t ≤ ‖HansonWright.randomVector X ω‖}).toReal ≥
        1 - 2 * exp (-(randomVectorLowerTailConstant * t ^ 2 / K ^ 4)) := by sorry
