-- Prove2me | Theorems.hex_0c.hex_5f.Thm_AnonymousDirectedCounting_Exact_sharp_upper_bound
-- name    : AnonymousDirectedCounting.Exact.sharp_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:14.21105+00:00
-- url     : https://prove2.me/theorems/0c5fa883-f3fa-5a0c-a278-6e79d3034d03
-- title:
--   Theorem 2 (upper bound): the combined algorithm halts all agents at $T(n,\ell)$
-- statement:
--   This is the upper-bound part of Theorem 2.
--
--   For $n\ge1$ and $1\le\ell\le n$ let
--   $$
--   T(n,\ell)=\begin{cases}n,&n=\ell,\\2n-1,&n>\ell,\ \ell=1,\\2n-2,&n>\ell,\ \ell\ge2.\end{cases}
--   $$
--   On every admissible dynamic network with $n$ agents and $\ell$ leaders, the combined algorithm (the all-leader test at round $\ell$, followed by the core test for $\ell=1$ or the sharp multi-leader test for $\ell\ge2$, for candidates $m=\ell+1,\ell+2,\dots$) makes every agent output $n$ and halt exactly at round $T(n,\ell)$: no agent produces an output at any earlier round, and every agent outputs $n$ at round $T(n,\ell)$.
--
--   This combines the case $n=\ell$ of Appendix C, Theorem 1 for $\ell=1$, and Lemma 7 for $\ell\ge2$.
--
--   **Formalization Note** `sharpProtocol` keeps the agent's vista as its state; `SimultaneousCountingAt` states that every agent's output is `none` before the round and `some n` at the round.
-- source:
--   Di Luna, Viglietta, STOC 2027 submission #455, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/455.pdf, Theorem 2 (printed p. 11, PDF p. 13); Appendix C (printed pp. 19-20, PDF pp. 21-22)

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost

set_option autoImplicit false

universe u

namespace AnonymousDirectedCounting.Exact

theorem sharp_upper_bound :
    ∀ (n : ℕ) (G : NetworkModel n), Admissible G →
      SimultaneousCountingAt sharpProtocol G (sharpTime n G.leaders.card) := by sorry

end AnonymousDirectedCounting.Exact
