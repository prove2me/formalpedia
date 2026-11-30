-- Prove2me | solution 1 for entropyIntegralENNRealTrunc_le_dyadic_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:10:15.345122+00:00
-- url     : https://prove2.me/submissions/44d5f7fa-82bd-4b04-a399-412ec6454f43

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_62.hex_06.Thm_entropyIntegralENNRealTrunc_le_dyadic_sum_strong

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D)
    {K : ℕ} (hK : 1 ≤ K) :
    let δ := D * (2 : ℝ)^(-(K : ℤ))
    entropyIntegralENNRealTrunc s δ D ≤ dyadicRHS_ENNReal s D K :=
  entropyIntegralENNRealTrunc_le_dyadic_sum_strong s hs K hK D hD
