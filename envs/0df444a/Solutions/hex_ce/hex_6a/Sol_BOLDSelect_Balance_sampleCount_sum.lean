-- Prove2me | solution 1 for BOLDSelect.Balance.sampleCount_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:17:25.400154+00:00
-- url     : https://prove2.me/submissions/83d492f2-9caa-46c8-b2de-2880cd1c6f5d

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) :
    ∑ x, sampleCount xs n x = n := by
  unfold sampleCount
  rw [← Finset.card_eq_sum_card_fiberwise (f := xs) (fun _ _ => Finset.mem_univ _)]
  simp
