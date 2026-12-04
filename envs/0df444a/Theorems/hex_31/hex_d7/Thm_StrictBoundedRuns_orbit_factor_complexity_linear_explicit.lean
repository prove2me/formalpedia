-- Prove2me | Theorems.hex_31.hex_d7.Thm_StrictBoundedRuns_orbit_factor_complexity_linear_explicit
-- name    : StrictBoundedRuns.orbit_factor_complexity_linear_explicit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T15:13:50.383373+00:00
-- url     : https://prove2.me/theorems/31d7e172-e16d-5bcd-b89a-a3608bdaa50e
-- title:
--   A nonrepeating strict orbit has at least linear factor complexity
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`), $K(w)=\sum_{a\in w}b_a$ (`wordClock`), $P(w)=\sum_{a\in w}t_a$ (`wordTernary`) and the integer numerator $N(w)$ with $2^{K(w)}\mathrm{walk}(w,x)=3^{P(w)}x+N(w)$ (`wordNumerator`).
--
--   **Theorem.** Let $x$ have an infinite strict itinerary $e$ (every prefix successful) whose cut states $x_n=\mathrm{walk}(e_0\dots e_{n-1},x)$ are pairwise distinct. Then for every $l\ge 0$
--
--   $$p_e(l)\ \ge\ \Big\lfloor \frac{11\,l}{\log_2(2187/2048)}\Big\rfloor-\Big\lceil\frac{\log_2(x+2)}{\log_2(2187/2048)}\Big\rceil .$$
--
--   Here $p_e(l)$ is the number of distinct length-$l$ factors of $e$, and $11/\log_2(2187/2048)\approx 116.11$. So an escaping strict orbit (one that never repeats a state) has a symbolic itinerary of at least linear complexity with an explicit slope; in particular it is not eventually periodic.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR13.lean, sha256 b4bdb7f25ab03fcb29f84a27650254ef03dd0a77548aee8e5eaf1b75ceb7ab97. Original formalization of this contribution; no external source. Theorem orbit_factor_complexity_linear_explicit.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c6.hex_5e.Def_collatzStrictBoundedRunsFactors

namespace StrictBoundedRuns

theorem orbit_factor_complexity_linear_explicit
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hdistinct : Function.Injective (itineraryState e x))
    (l : ℕ) :
    Nat.floor (11 * (l : ℝ) / logTwo ((2187 : ℝ) / 2048)) -
        orbitFactorOffset x ≤ orbitFactorComplexity e l := by sorry

end StrictBoundedRuns
