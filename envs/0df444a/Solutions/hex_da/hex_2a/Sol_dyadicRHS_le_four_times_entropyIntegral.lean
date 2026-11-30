-- Prove2me | solution 1 for dyadicRHS_le_four_times_entropyIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:10:16.341956+00:00
-- url     : https://prove2.me/submissions/acada68b-3689-4d15-8cbf-7b496467bc8e

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_46.hex_3e.Thm_dyadicRHS_le_twice_entropyIntegralTrunc_add_tail
import Theorems.hex_84.hex_0a.Thm_entropyIntegralTrunc_le_entropyIntegral
import Theorems.hex_90.hex_25.Thm_delta_sqrtEntropy_le_entropyIntegral

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D)
    {K : ℕ} (hK : 1 ≤ K)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤) :
    dyadicRHS_real s D K ≤ 4 * entropyIntegral s D := by
  -- δ = D * 2^{-K}
  let δ := D * (2 : ℝ)^(-(K : ℤ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_D : δ ≤ D := by
    simp only [δ]
    have h1 : (2 : ℝ) ^ (-(K : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by simp)
    calc D * (2 : ℝ) ^ (-(K : ℤ)) ≤ D * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hD)
      _ = D := mul_one D
  -- Step 1: dyadicRHS ≤ 2 * entropyIntegralTrunc + 2 * δ * sqrtEntropy δ s
  have h_dyadic_upper := dyadicRHS_le_twice_entropyIntegralTrunc_add_tail hs hD hK
  -- Step 2: entropyIntegralTrunc ≤ entropyIntegral
  have h_trunc_le := entropyIntegralTrunc_le_entropyIntegral hD K hfinite
  -- Step 3: δ * sqrtEntropy δ s ≤ entropyIntegral
  have h_tail_le := delta_sqrtEntropy_le_entropyIntegral hs hδ_pos hδ_le_D hfinite
  -- Combine
  calc dyadicRHS_real s D K
      ≤ 2 * entropyIntegralTrunc s δ D + 2 * δ * sqrtEntropy δ s := h_dyadic_upper
    _ ≤ 2 * entropyIntegral s D + 2 * entropyIntegral s D := by linarith
    _ = 4 * entropyIntegral s D := by ring
