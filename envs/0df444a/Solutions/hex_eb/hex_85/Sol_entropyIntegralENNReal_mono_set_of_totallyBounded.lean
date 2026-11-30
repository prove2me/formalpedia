-- Prove2me | solution 1 for entropyIntegralENNReal_mono_set_of_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:10.27117+00:00
-- url     : https://prove2.me/submissions/0a495a99-07b5-4754-9de1-fe22c37f7fa5

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_d7.hex_70.Thm_entropyIntegralENNReal_mono_set

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s₁ s₂ : Set A} {D : ℝ}
    (hsub : s₁ ⊆ s₂) (hs₂ : TotallyBounded s₂) :
    entropyIntegralENNReal s₁ D ≤ entropyIntegralENNReal s₂ D := by
  apply entropyIntegralENNReal_mono_set hsub
  intro eps heps _
  exact coveringNumber_lt_top_of_totallyBounded heps hs₂
