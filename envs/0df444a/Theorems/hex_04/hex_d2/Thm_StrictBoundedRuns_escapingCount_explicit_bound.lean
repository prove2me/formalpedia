-- Prove2me | Theorems.hex_04.hex_d2.Thm_StrictBoundedRuns_escapingCount_explicit_bound
-- name    : StrictBoundedRuns.escapingCount_explicit_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T15:35:39.552501+00:00
-- url     : https://prove2.me/theorems/04d29efa-c89e-5a63-be9a-1094abeeb115
-- title:
--   Explicit power saving for the number of escaping starts of strict guarded Collatz words
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$, the predicate "$w$ is successful from $x$", the word clock $\mathrm{wordClock}(w)=\sum_{a\in w}\kappa(a)$ ($\kappa(A)=11$, $\kappa(B)=16$), $\log_2$ (`logTwo`), $\tau$, and the objects of the bundle `collatzStrictBoundedRunsEscape` (clock cutoff words $W_h$, weights $0.6132$ and $0.3863$, strict cycles, escaping starts and their count).
--
--   **Theorem.** Let $E(N)$ be the number of $x\le\lfloor N\rfloor$ with $\tau(x)=\infty$ that do not lie on a strict cycle. For every real $N\ge 2$,
--
--   $$E(N)\;\le\;2^{237}\,N^{149/2000}\,(\log_2 N)^{162/5}.$$
--
--   So the starts admitting successful guarded words of unbounded clock, apart from cycle points, have density zero, with an explicit power saving $N^{0.0745+o(1)}$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunEscape.lean, sha256 3307f8419cf58e202df655415043c5bda26ede7691917621bbbc1abf09baf89a (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem escapingCount_explicit_bound.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_09.hex_68.Def_collatzStrictBoundedRunsEscape

namespace StrictBoundedRuns

theorem escapingCount_explicit_bound
    {N : ℝ} (hN : 2 ≤ N) :
    (escapingCount N : ℝ) ≤
      (2 : ℝ) ^ (237 : ℕ) *
        N ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (162 / 5 : ℝ) := by sorry

end StrictBoundedRuns
