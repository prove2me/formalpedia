-- Prove2me | solution 1 for BOLDSelect.Balance.sampleMean_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:17:24.751759+00:00
-- url     : https://prove2.me/submissions/160ade8a-89e6-4e05-a6fb-7c31d0c13f1b

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M)
    (x : Fin M) (μx : ℝ)
    (hLLN : Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop (𝓝 μx))
    (hN : Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    Tendsto (fun n => sampleMean θ0 w xs n x) atTop (𝓝 μx) := by
  refine (hLLN.comp hN).congr' ?_
  filter_upwards [hN.eventually_ge_atTop 1] with n hn
  simp [sampleMean, Nat.one_le_iff_ne_zero.1 hn]
