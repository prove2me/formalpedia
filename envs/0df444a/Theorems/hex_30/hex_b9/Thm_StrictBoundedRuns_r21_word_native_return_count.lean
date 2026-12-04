-- Prove2me | Theorems.hex_30.hex_b9.Thm_StrictBoundedRuns_r21_word_native_return_count
-- name    : StrictBoundedRuns.r21_word_native_return_count
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T17:37:14.618916+00:00
-- url     : https://prove2.me/theorems/30b98886-b132-5ae2-a98d-f58f6c594021
-- title:
--   Native fixed residues of a word map modulo $5^{t+1}$ number $0$ or $5^{\min(t,v_5(a-1))}$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, and the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds) from `collatzStrictBoundedRuns`, and the objects of the bundles `collatzStrictBoundedRunsOrbit` and `collatzStrictBoundedRunsCycle`.
--
--   **Theorem.** For every $t\ge 0$ and every word $w$, let $a$ be the multiplier $2^{-\mathrm{clock}(w)}3^{\mathrm{wordTernary}(w)}$ of the affine map $F_w(x)=2^{-\mathrm{clock}(w)}(3^{\mathrm{wordTernary}(w)}x+N(w))$ on $\mathbb{Z}/5^{t+1}$. The number of residues $x\in\mathbb{Z}/5^{t+1}$ with $x\equiv 4\pmod 5$ and $F_w(x)=x$ is either $0$ or
--
--   $$5^{\min(t,\,v_5(a-1))},$$
--
--   where $v_5(a-1)$ is the valuation of the canonical representative, taken as $t+1$ when $a=1$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR8b.lean, sha256 d27bca23f46d17c13e2196d2fbd7aaba157070f7c589289154a7c5ed37cc22a6 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem r21_word_native_return_count.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_4c.hex_0f.Def_collatzStrictBoundedRunsCycle

namespace StrictBoundedRuns

theorem r21_word_native_return_count (t : ℕ) (w : List Letter) :
    Nat.card (r21NativeReturns t w) = 0 ∨
      Nat.card (r21NativeReturns t w) =
        5 ^ min t (r21Val5 (t + 1) (r21WordMultiplier t w - 1)) := by sorry

end StrictBoundedRuns
