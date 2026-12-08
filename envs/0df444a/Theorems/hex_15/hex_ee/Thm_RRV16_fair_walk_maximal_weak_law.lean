-- Prove2me | Theorems.hex_15.hex_ee.Thm_RRV16_fair_walk_maximal_weak_law
-- name    : RRV16.fair_walk_maximal_weak_law
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T19:45:11.334159+00:00
-- url     : https://prove2.me/theorems/15ee7632-662f-50a2-ae63-3b199feb89a1
-- title:
--   First-order Darling–Erdős law for the maximum of a fair sign walk
-- statement:
--   Choose a word of length $n$ uniformly from the binary cube, read its letters as independent signs $+1,-1$, and write $S_k$ for the sum of the first $k$ signs. The random quantity $\max_{1\leq k\leq n} S_k/\sqrt{k\log\log n}$ converges in probability to $\sqrt{2}$. Equivalently, for every positive tolerance, the fraction of words whose normalized maximum differs from $\sqrt{2}$ by at least that tolerance tends to zero.
-- source:
--   D. A. Darling and P. Erdős, A limit theorem for the maximum of normalized sums of independent random variables, Duke Mathematical Journal 23 (1956), 143–155, Theorem 1 (first-order consequence for independent fair signs). https://old.renyi.hu/~p_erdos/1956-01.pdf

import Mathlib

open Filter
open scoped BigOperators Topology

namespace RRV16

/-- First-order Darling–Erdős law for uniform sign words. The largest standardized
prefix, divided by the square root of log log n, converges in probability to √2. -/
theorem fair_walk_maximal_weak_law (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      let M (w : Fin n → Bool) := ⨆ j : Fin n,
        (∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0) /
          Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ)))
      ((Finset.univ.filter (fun w : Fin n → Bool => ε ≤ |M w - Real.sqrt 2|)).card : ℝ) /
        (2 : ℝ) ^ n) atTop (𝓝 0) := by
  sorry

end RRV16
