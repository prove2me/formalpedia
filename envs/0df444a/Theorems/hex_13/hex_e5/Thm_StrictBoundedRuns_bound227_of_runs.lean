-- Prove2me | Theorems.hex_13.hex_e5.Thm_StrictBoundedRuns_bound227_of_runs
-- name    : StrictBoundedRuns.bound227_of_runs
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T02:22:20.626512+00:00
-- url     : https://prove2.me/theorems/13e535f5-4ef2-535e-92d1-90ddbfbc0886
-- title:
--   Word clock below $227\log_2 x$ for strict guarded words with at most 104 maximal $A$-runs
-- statement:
--   Use the guarded maps $A,B$, the guards $v_2(81x+7)\in\{11,16\}$, the native start condition $x\equiv 9 \pmod{10}$, the word clock and the $A$-run count of the definition bundle `collatzStrictBoundedRuns`.
--
--   **Theorem.** Let $w$ be a nonempty word over $\{A,B\}$ and $x\in\mathbb{N}$ such that $w$ is successful from $x$: $x\equiv 9 \pmod{10}$ and every letter is guarded at the value reached before it. If $w$ has at most $104$ maximal runs of the letter $A$, then
--
--   $$\sum_{i}\kappa(a_i) \;<\; 227\,\log_2 x,$$
--
--   where $\kappa(A)=11$ and $\kappa(B)=16$. In words: the total number of binary digits consumed by a successful word is bounded by a fixed multiple of the logarithm of its starting value, as long as the word alternates between $A$-runs and $B$-runs fewer than $105$ times. No bound on the length of the individual runs is assumed.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunFull.lean, sha256 921e1b41769bed173e4ef85e6e4a120ed2ff37b1bfc3388982acdba54256be54 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem bound227_of_runs.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_d4.hex_84.Def_collatzStrictBoundedRuns

namespace StrictBoundedRuns

theorem bound227_of_runs {w : List Letter} {x : ℕ}
    (h : Successful w x) (hne : w ≠ [])
    (hruns : aRuns w ≤ 104) :
    (wordClock w : ℝ) < 227 * logTwo (x : ℝ) := by sorry

end StrictBoundedRuns
