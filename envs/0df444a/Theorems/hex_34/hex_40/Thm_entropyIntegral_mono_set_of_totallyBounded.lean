-- Prove2me | Theorems.hex_34.hex_40.Thm_entropyIntegral_mono_set_of_totallyBounded
-- name    : entropyIntegral_mono_set_of_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:59.043195+00:00
-- url     : https://prove2.me/theorems/3440a39d-4a52-5e3d-9d64-da49ac502cda
-- title:
--   entropy Integral mono set of totally Bounded: entropy Integral mono set of totally Bounded
-- statement:
--   Entropy integral is monotone in the set for totally bounded sets (with finiteness).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L522-L528
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L522-L528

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

theorem entropyIntegral_mono_set_of_totallyBounded {s₁ s₂ : Set A} {D : ℝ}
    (hsub : s₁ ⊆ s₂) (hs₂ : TotallyBounded s₂)
    (hfinite₂ : entropyIntegralENNReal s₂ D ≠ ⊤) :
    entropyIntegral s₁ D ≤ entropyIntegral s₂ D := by sorry
