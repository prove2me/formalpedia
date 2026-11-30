-- Prove2me | Theorems.hex_46.hex_3e.Thm_dyadicRHS_le_twice_entropyIntegralTrunc_add_tail
-- name    : dyadicRHS_le_twice_entropyIntegralTrunc_add_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:56.449134+00:00
-- url     : https://prove2.me/theorems/463e9bc3-2441-5a30-a7dc-70b772ac79b0
-- title:
--   dyadic RHS le twice entropy Integral Trunc add tail: dyadic RHS le twice entropy Integral Trunc add tail
-- statement:
--   Dyadic RHS bounded by twice truncated integral plus tail.
--
--   For antitone f ≥ 0 and dyadic points εⱼ = D · 2^{-j}:
--     εⱼ · f(εⱼ) ≤ 2 · ∫_{ε_{j+1}}^{εⱼ} f(t) dt
--
--   Summing: dyadicRHS ≤ 2 · entropyIntegralTrunc + 2δf(δ).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L962-L1292
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L962-L1292

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem dyadicRHS_le_twice_entropyIntegralTrunc_add_tail
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D)
    {K : ℕ} (hK : 1 ≤ K) :
    let δ := D * (2 : ℝ)^(-(K : ℤ))
    dyadicRHS_real s D K ≤ 2 * entropyIntegralTrunc s δ D + 2 * δ * sqrtEntropy δ s := by sorry
