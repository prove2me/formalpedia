-- Prove2me | Theorems.hex_26.hex_99.Thm_StrictBoundedRuns_strict_cycle_min_ge
-- name    : StrictBoundedRuns.strict_cycle_min_ge
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T17:37:14.58081+00:00
-- url     : https://prove2.me/theorems/2699bfed-bbae-505a-bb89-d0e7080923ba
-- title:
--   A strict guarded cycle rooted at its minimum has minimum at least 919183948503849
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, and the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds) from `collatzStrictBoundedRuns`, and the objects of the bundles `collatzStrictBoundedRunsOrbit` and `collatzStrictBoundedRunsCycle`.
--
--   **Theorem.** Let $w$ be a nonempty word successful from $x$ with $\mathrm{walk}(w,x)=x$, and suppose $x\le\mathrm{walk}(u,x)$ for every prefix $u$ of $w$ (the cycle is rooted at its minimum). Then
--
--   $$x\ \ge\ 919183948503849.$$
--
--   No assumption is made that $w$ is a least period.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR8b.lean, sha256 d27bca23f46d17c13e2196d2fbd7aaba157070f7c589289154a7c5ed37cc22a6 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem strict_cycle_min_ge.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_4c.hex_0f.Def_collatzStrictBoundedRunsCycle

namespace StrictBoundedRuns

theorem strict_cycle_min_ge {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x)
    (hmin : ∀ u : List Letter, List.IsPrefix u w → x ≤ walk u x) :
    919183948503849 ≤ x := by sorry

end StrictBoundedRuns
