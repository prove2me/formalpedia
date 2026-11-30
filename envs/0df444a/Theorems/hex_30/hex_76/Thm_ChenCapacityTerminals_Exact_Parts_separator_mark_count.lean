-- Prove2me | Theorems.hex_30.hex_76.Thm_ChenCapacityTerminals_Exact_Parts_separator_mark_count
-- name    : ChenCapacityTerminals.Exact.Parts.separator_mark_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:22:05.180198+00:00
-- url     : https://prove2.me/theorems/307678e5-1b97-5d17-bf46-5c70032afac2
-- title:
--   Corollary 4.1: at most $b(V)/(t_d+1)\le n/d$ separator marks for $t_d=\lceil Md/n\rceil$
-- statement:
--   This is the mark count in the proof of Corollary 4.1: "There are at most $b(V)/(t_d+1)\le n/d$ mass-separator marks."
--
--   Let $n,d\ge 1$, let $M=m+n$, and let the weighted separator threshold be
--   $$t_d=\left\lceil\frac{Md}{n}\right\rceil .$$
--   Suppose $k$ marks each remove a disjoint portion of integer mass at least $t_d+1$, out of a total mass $b(V)\le M$, so that $k\,(t_d+1)\le b(V)$. Then
--   $$k\le\frac nd .$$
--
--   Together with the $\widetilde O(n/d)$ source representatives and greedy-cover vertices, this bounds the number of probes by $|P_d|=\widetilde O(n/d)$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, proof of Corollary 4.1: 'There are at most b(V)/(td + 1) ≤ n/d mass-separator marks' (with td = ⌈Md/n⌉, b(V) ≤ M).

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Parts

theorem separator_mark_count (M n d k bV : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hb : bV ≤ M)
    (hk : k * (⌈(M * d : ℝ) / n⌉₊ + 1) ≤ bV) :
    (k : ℝ) ≤ (n : ℝ) / d := by sorry

end ChenCapacityTerminals.Exact.Parts
