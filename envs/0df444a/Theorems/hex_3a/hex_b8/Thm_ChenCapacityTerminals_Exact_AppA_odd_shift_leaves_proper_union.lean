-- Prove2me | Theorems.hex_3a.hex_b8.Thm_ChenCapacityTerminals_Exact_AppA_odd_shift_leaves_proper_union
-- name    : ChenCapacityTerminals.Exact.AppA.odd_shift_leaves_proper_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:59:09.982596+00:00
-- url     : https://prove2.me/theorems/3ab83758-c4df-5cc3-84ac-4ec0b12215dc
-- title:
--   Proposition A.1: an odd shift on $\mathbb Z/2^a$ leaves every nonempty proper index set
-- statement:
--   This is the Hamilton-cycle step in the uniqueness argument of Proposition A.1 (a first-batch obstruction on a sparse graph).
--
--   Let $k=2^a$ be a power of two, and let $h$ be odd. Index the target clusters $C_0,\dots,C_{k-1}$ by $\mathbb Z/k$, and let $I\subseteq\mathbb Z/k$ be a nonempty proper set of cluster indices. Then some $i\in I$ has $i+h\notin I$.
--
--   Since there is a perfect matching from $C_{i+h}$ to $C_i$ for every $i$ and every odd offset $h$, this says that a nonempty proper union of target clusters receives a whole matching for each offset. In the paper: "For each odd $h$, the step $h$ traverses a Hamilton cycle on the $k$ cluster indices because $k$ is a power of two. A nonempty proper union of clusters therefore receives a whole matching for each offset." Together with $b^2W>kA$, this proves that the minimum rooted sink side is unique.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, proof of Proposition A.1, 'Unique optimum': 'For each odd h, the step h traverses a Hamilton cycle on the k cluster indices because k is a power of two. A nonempty proper union of clusters therefore receives a whole matching for each offset.'

import Mathlib.Data.ZMod.Units
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppA

theorem odd_shift_leaves_proper_union (a : ℕ) (h : ℕ) (hodd : Odd h) (I : Finset (ZMod (2 ^ a)))
    (hne : I.Nonempty) (hprop : ∃ x, x ∉ I) :
    ∃ i ∈ I, i + (h : ZMod (2 ^ a)) ∉ I := by sorry

end ChenCapacityTerminals.Exact.AppA
