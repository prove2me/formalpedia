-- Prove2me | Theorems.hex_3c.hex_bb.Thm_BOLDSelect_Balance_sampleCount_le_of_le_at_samples
-- name    : BOLDSelect.Balance.sampleCount_le_of_le_at_samples
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:25:29.044495+00:00
-- url     : https://prove2.me/theorems/3cbbd6aa-bc2d-57f4-a525-59771129f7e8
-- title:
--   A bound on $N^n_x$ at the stages that sample $x$ holds at all stages
-- statement:
--   Let $x^0,x^1,\dots$ be an allocation sequence with sample sizes $N^n_x$, and let $g$ be a nondecreasing real sequence. Suppose that, from some stage $n_1$ on, the sample size of $x$ is bounded by $g$ at every stage at which $x$ is sampled:
--
--   $$n\ge n_1,\ x^n=x\ \Longrightarrow\ N^n_x\le g(n).$$
--
--   Then for every $n\ge n_1$,
--
--   $$N^n_x\le\max\{N^{n_1}_x,\ g(n)+1\}.$$
--
--   It turns a bound valid at the decision times of the algorithm into a bound valid at all times. The proof of Theorem 2 (all sample sizes are of the same order) uses it in this form.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3370 (sample sizes); used for Theorem 2, §4 p. 3374

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem sampleCount_le_of_le_at_samples {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) (g : ℕ → ℝ)
    (hg : Monotone g) (n1 : ℕ)
    (h : ∀ n ≥ n1, xs n = x → (sampleCount xs n x : ℝ) ≤ g n) :
    ∀ n ≥ n1, (sampleCount xs n x : ℝ) ≤ max (sampleCount xs n1 x : ℝ) (g n + 1) := by sorry

end BOLDSelect.Balance
