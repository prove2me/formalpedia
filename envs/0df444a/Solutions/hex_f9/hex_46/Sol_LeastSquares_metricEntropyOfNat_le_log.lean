-- Prove2me | solution 1 for LeastSquares.metricEntropyOfNat_le_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:04:42.078837+00:00
-- url     : https://prove2.me/submissions/a0cffbea-601a-4e4c-a589-9ca041987b5d

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {m : ℕ} {N : ℝ} (hN_pos : 1 < N) (hm_le : (m : ℝ) ≤ N) :
    metricEntropyOfNat m ≤ Real.log N := by
  unfold metricEntropyOfNat
  split_ifs with h
  · exact Real.log_nonneg (le_of_lt hN_pos)
  · push Not at h
    apply Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < m)) hm_le
end LeastSquares
