-- Prove2me | Theorems.hex_44.hex_38.Thm_StrictBoundedRuns_hasStrictPredecessor_iff_periodResidue
-- name    : StrictBoundedRuns.hasStrictPredecessor_iff_periodResidue
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T18:31:17.423532+00:00
-- url     : https://prove2.me/theorems/4438c79d-1b56-543a-8fd4-e66eed8ad71a
-- title:
--   A state has a strict one-step predecessor iff it lies in one of 28 classes modulo $10\cdot 3^{10}$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds), the word clock $\mathrm{clock}(w)=\sum b_a$, and from `collatzStrictBoundedRunsCycle` the ternary exponent $P(w)=\sum t_a$ and the ordered numerator $N_w$ ($N_{[\,]}=0$, $N_{a::w}=3^{P(w)}c_a+2^{b_a}N_w$); the objects of `collatzStrictBoundedRunsBackward` are described in that bundle.
--
--   **Theorem.** For every $y\in\mathbb{N}$, there exist a letter $a$ and a native $x$ whose $a$-guard holds with $\mathrm{step}(a,x)=y$ if and only if
--
--   $$y \bmod 590490\ \in\ \{729\}\cup\{11799+21870\,i : 0\le i<27\}.$$
--
--   The $A$-images form the single class $11799$ modulo $10\cdot 3^7$ and the $B$-images the single class $729$ modulo $10\cdot 3^{10}$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR9.lean, sha256 816e36bf0301f00454bafd3f4530e8a7e3e91d29464570ed1b2cc77f10067017 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem hasStrictPredecessor_iff_periodResidue.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c9.hex_6b.Def_collatzStrictBoundedRunsBackward

namespace StrictBoundedRuns

theorem hasStrictPredecessor_iff_periodResidue (y : ℕ) :
    HasStrictPredecessor y ↔
      y % oneStepBackwardPeriod ∈ oneStepBackwardResidues := by sorry

end StrictBoundedRuns
