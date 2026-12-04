-- Prove2me | Theorems.hex_2b.hex_3c.Thm_StrictBoundedRuns_effective_run_budget_corollary
-- name    : StrictBoundedRuns.effective_run_budget_corollary
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T19:33:10.589467+00:00
-- url     : https://prove2.me/theorems/2b3c2e56-9a10-5059-8839-e7834493593d
-- title:
--   Binary clock bounded by a run budget times log x
-- statement:
--   Use the guarded maps of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$, allowed when $v_2(81x+7)=11$, and $B(x)=(3^{10}x+5103)/2^{16}$, allowed when $v_2(81x+7)=16$ (`Guard`, `step`). A word $w$ over $\{A,B\}$ is successful from $x$ (`Successful`) when $x\equiv 9 \pmod{10}$ and every letter is allowed along its walk; `walk w x` is the endpoint. Let $K(w)$ be the binary clock (`wordClock`: $11$ per $A$, $16$ per $B$), $P(w)$ the ternary clock ($7$ per $A$, $10$ per $B$), $N(w)$ the integer numerator of $w$ (`wordNumerator`), and $D(w)=2^{K(w)}-3^{P(w)}$ (`stammeringDenominator`). `aRuns w` is the number of maximal runs of consecutive letters $A$ in $w$, and $w^k$ (`repeatBlock`) is the $k$-fold concatenation.
--
--   **Theorem.** Define $E_0=1$ and, for $j\ge0$, $T_j=1+(1+\alpha)E_j$ and $E_{j+1}=\max\big(T_j,\ 1+(1-\beta)T_j\big)$ with $\alpha=862/100000$ and $\beta=937/100000$ (`effectiveRunBudget`). If $w$ is successful from the natural number $x\ge1$ and `aRuns w` $\le r$, then
--
--   $$K(w)\ \le\ E_r\,\big(\log_2 x+14\big).$$
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR21.lean, sha256 356fa66742dabd9d5f6e8b5334ac899180c05b7d596ad64de39c63cc32d06df2. Original formalization of this contribution; no external source. Theorem effective_run_budget_corollary.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_c5.hex_c1.Def_collatzStrictBoundedRunsBudget

namespace StrictBoundedRuns

theorem effective_run_budget_corollary
    (w : List Letter) (x r : ℕ) (h : Successful w x)
    (hx : 1 ≤ x) (hr : aRuns w ≤ r) :
    (wordClock w : ℝ) ≤ effectiveRunBudget r * (Real.logb 2 (x : ℝ) + 14) := by sorry

end StrictBoundedRuns
