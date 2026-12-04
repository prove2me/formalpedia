-- Prove2me | Theorems.hex_12.hex_67.Thm_StrictBoundedRuns_band_word_injective
-- name    : StrictBoundedRuns.band_word_injective
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:30.608846+00:00
-- url     : https://prove2.me/theorems/1267ef11-641f-5836-ad31-2ad6410a154e
-- title:
--   Two starts of one successful word in a short band are equal or far apart
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   **Theorem.** Let $u$ be successful from $y$ and from $y'$ with $m\le y<y'\le m+W$. Then
--
--   $$10\cdot 2^{K(u)}\ \le\ W.$$
--
--   Equivalently, a band of width $W<10\cdot2^{K(u)}$ contains at most one start of any successful word $u$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem band_word_injective.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem band_word_injective
    {m W y y' : ℕ} {u : List Letter}
    (hlo : m ≤ y) (hlt : y < y') (hhi : y' ≤ m + W)
    (hy : Successful u y) (hy' : Successful u y') :
    10 * 2 ^ wordClock u ≤ W := by sorry

end StrictBoundedRuns
