-- Prove2me | solution 1 for entropyIntegralENNRealTrunc_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:27.893389+00:00
-- url     : https://prove2.me/submissions/918e689e-1b3d-4709-bec5-b98384018825

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_56.hex_77.Thm_dudleyIntegrand_anti_eps_of_totallyBounded
import Theorems.hex_f1.hex_9a.Thm_setLIntegral_Ioc_le_length_mul_sup

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {δ D : ℝ}
    (hδ : 0 < δ) (hs : TotallyBounded s) :
    entropyIntegralENNRealTrunc s δ D < ⊤ := by
  unfold entropyIntegralENNRealTrunc
  -- dudleyIntegrand is bounded by dudleyIntegrand δ s on (δ, D]
  have hbound : ∀ x ∈ Set.Ioc δ D, dudleyIntegrand x s ≤ dudleyIntegrand δ s := by
    intro x hx
    exact dudleyIntegrand_anti_eps_of_totallyBounded hδ (le_of_lt hx.1) hs
  calc ∫⁻ eps in Set.Ioc δ D, dudleyIntegrand eps s
      ≤ ENNReal.ofReal (D - δ) * dudleyIntegrand δ s :=
        setLIntegral_Ioc_le_length_mul_sup hbound
    _ < ⊤ := by
        apply ENNReal.mul_lt_top
        · exact ENNReal.ofReal_lt_top
        · unfold dudleyIntegrand
          exact ENNReal.ofReal_lt_top
