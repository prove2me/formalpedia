-- Prove2me | Theorems.hex_34.hex_73.Thm_ChenCapacityTerminals_Exact_AppB_padding_and_marks
-- name    : ChenCapacityTerminals.Exact.AppB.padding_and_marks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:58:18.506682+00:00
-- url     : https://prove2.me/theorems/34734c10-f0a6-4e05-9649-e38420b4e189
-- title:
--   Proposition B.1: $g>n/d$ padding sources; block pieces $\le 3d<t$, bridges mark ($18d<t\le60d$)
-- statement:
--   These are the padding and separator-mark counts in the proof of Proposition B.1 (a unique optimum attaining the logarithmic loss).
--
--   Let $s<d$, let $N$ be the vertex count before padding, add $g=\lfloor N/(d-s)\rfloor+1$ padding sets of $s$ vertices each, and write $n=N+gs$. Then:
--
--   1. $n<gd$, i.e. $g>n/d$, so the newly merged padding sources force all merge rounds to run;
--   2. for a block $W_i$ with $1\le|W_i|=w\le d$, the piece formed by $W_i$ and its $d-w$ private leaves has indegree-plus-one mass
--   $$d+w+2(d-w)+1=3d-w+1\le 3d ,$$
--   counting $d$ vertex units, $w$ cycle arcs, two arcs per private leaf, and the single arc $x\to a_i$;
--   3. each bridge leaf has mass $1+1+32=34$: its own unit, its heavy parent arc, and $32$ circulant arcs;
--   4. if $18n<M<60n$ (here $M=m+n$), the weighted threshold $t=\lceil Md/n\rceil$ satisfies
--   $$18d<t\le 60d,\qquad 3d<t,\qquad t<10d\cdot34 .$$
--   So a block piece stays below $t$, while the $10d$ private leaves of a bridge, of mass $34$ each, exceed $t$, and the bridge marks.
--
--   In the paper: "$g=\lfloor N/(d-s)\rfloor+1$ … so $g>n/d$", "A block piece has mass $3d-|W_i|+1\le3d$", "each bridge leaf retains $34$, so each bridge again marks at $t=\lceil Md/n\rceil$", and "For all large $h$ we have $18<M/n<60$".
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1: padding 'g = ⌊N/(d−s)⌋ + 1 ... Write n = N + gs, so g > n/d'; 'The separator marks' paragraph: 18 < M/n < 60, bridge leaf retains 34, block piece mass 3d − |W_i| + 1 ≤ 3d.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppB

theorem padding_and_marks (d s N g n : ℕ) (hs : s < d) (hg : g = N / (d - s) + 1) (hn : n = N + g * s) :
    -- the padding count forces more than n/d sources
    n < g * d ∧
    -- a block piece (W_i and its d - |W_i| private leaves) has indegree-plus-one mass ≤ 3d
    (∀ w : ℕ, 1 ≤ w → w ≤ d → d + w + 2 * (d - w) + 1 = 3 * d - w + 1 ∧ 3 * d - w + 1 ≤ 3 * d) ∧
    -- a bridge leaf: one unit, its heavy parent arc, and 32 circulant arcs
    1 + 1 + 32 = 34 ∧
    -- with 18 n < M < 60 n the weighted threshold t = ⌈M d / n⌉ lies in (18 d, 60 d],
    -- so a block piece (≤ 3d) stays below t and 10 d bridge leaves of mass 34 exceed it
    (∀ M : ℕ, 0 < n → 18 * n < M → M < 60 * n →
      18 * d < ⌈(M : ℝ) * d / n⌉₊ ∧ ⌈(M : ℝ) * d / n⌉₊ ≤ 60 * d ∧
      3 * d < ⌈(M : ℝ) * d / n⌉₊ ∧ ⌈(M : ℝ) * d / n⌉₊ < 10 * d * 34) := by sorry

end ChenCapacityTerminals.Exact.AppB
