-- Prove2me | Theorems.hex_19.hex_c5.Thm_CryptoMiningMFG_adaptive_clock_product_mean_one
-- name    : CryptoMiningMFG.adaptive_clock_product_mean_one
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:45:22.074777+00:00
-- url     : https://prove2.me/theorems/19c53273-de22-5125-889a-5f595570f2e9
-- title:
--   Mean-one products for adaptively censored exponential clocks
-- statement:
--   For any positive tilt z and any finite number of independent unit exponential clocks, choose each nonnegative threshold measurably from the preceding clocks. The product of the factors z exp((1−z)e) on a hit e ≤ h and exp((1−z)h) on survival has expectation one. Thresholds may be unbounded.
-- source:
--   Supporting lemma for the clock model of Li, Reppen and Sircar, A Mean Field Games Model for Cryptocurrency Mining, https://arxiv.org/abs/1912.01952v2, equations (2.2)–(2.3) and Proposition 3.1.

import Mathlib
import Definitions.hex_4f.hex_fb.Def_CryptoMiningMFG_RewardProcess

open MeasureTheory ProbabilityTheory Set CryptoMiningMFG
open scoped ENNReal

theorem CryptoMiningMFG.adaptive_clock_product_mean_one (z : ℝ) (hz : 0 < z) (h : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (mh : ∀ j, Measurable (h j)) (hn : ∀ j p, 0 ≤ h j p) (N : ℕ) :
    (∫⁻ E : ℕ → ℝ, ∏ j ∈ Finset.range N, ENNReal.ofReal
      (if E j ≤ h j (fun i => E i.val) then z * Real.exp ((1-z)*E j)
       else Real.exp ((1-z)*h j (fun i => E i.val))) ∂clockLaw) = 1 := by sorry
