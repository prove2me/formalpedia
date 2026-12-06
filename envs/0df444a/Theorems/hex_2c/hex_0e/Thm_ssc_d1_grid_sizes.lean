-- Prove2me | Theorems.hex_2c.hex_0e.Thm_ssc_d1_grid_sizes
-- name    : ssc_d1_grid_sizes
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:32.256887+00:00
-- url     : https://prove2.me/theorems/2c0e451a-3171-5691-bcd2-f75ca8d1cf7e
-- title:
--   Bit sizes of the integral Cauchy numerator and denominator
-- statement:
--   For a grid of length N, every numerator coefficient has magnitude at most (2N)^N, the list has at most N+1 entries, and the integer denominator has magnitude at most N^N.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, grid arithmetic bounds. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_f8.hex_82.Def_SscGridEvaluation

theorem ssc_d1_grid_sizes {a : ℕ} (t r : Ssc.D1.Grid a) :
    let N := 2^(a+1)
    (Ssc.D1.gridNumerator t r).length ≤ N+1 ∧
      (∀ c ∈ Ssc.D1.gridNumerator t r, Int.natAbs c ≤ (2*N)^N) ∧
      (Ssc.D1.derivativeAt t).natAbs ≤ N^N := by sorry
