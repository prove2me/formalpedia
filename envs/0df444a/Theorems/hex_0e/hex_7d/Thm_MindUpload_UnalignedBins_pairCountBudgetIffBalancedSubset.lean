-- Prove2me | Theorems.hex_0e.hex_7d.Thm_MindUpload_UnalignedBins_pairCountBudgetIffBalancedSubset
-- name    : MindUpload.UnalignedBins.pairCountBudgetIffBalancedSubset
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T20:39:23.896139+00:00
-- url     : https://prove2.me/theorems/0e7d0835-7cc8-55f3-b1c6-c7dc0ec1416b
-- title:
--   A collision-budget criterion for merging two-bin shard histograms with lost label alignment
-- statement:
--   The Distributed Mind Uploading project merges accepted shard histograms to count pairs of models with equal outputs. Suppose every shard contains a complete histogram for two global output classes, but the export retained only the sorted counts $l_i\le h_i$: it no longer records which class received $h_i$. Assume counts are nonnegative integers, shards are disjoint, and either orientation is independently possible for every shard.
--
--   Write $N=\sum_i(h_i+l_i)$, $w_i=h_i-l_i$, and $W=\sum_iw_i$. Let $B$ be an integer collision budget. Prove that some consistent alignment gives at most $B$ equal-output unordered model pairs in the pooled sample if and only if some subset $S$ of shards satisfies
--   $$
--    (2\sum_{i\in S}w_i-W)^2\le 4B+2N-N^2.
--   $$
--   Both sides use the same orientation: the shards in $S$ put their higher count in the first class, and all other shards put it in the second class. Count pairs after merging, not inside each shard. The Lean statement uses twice the unordered count, $a(a-1)+b(b-1)$ for pooled counts $a,b$, to stay over the integers.
--
--   For example, two local histograms $(1,4)$ and $(1,3)$ allow pooled totals $(4,5)$ or $(2,7)$, up to a global swap. Their collision counts are 16 and 22. The criterion is exact even when parity or an unattainable subset sum prevents perfect balance. For even $N$ and the ideally balanced budget $2\binom{N/2}{2}$, the criterion reduces to an exact equal-sum partition. It does not infer the actual label alignment, address missing shard counts, or model more than two classes.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MindUpload.UnalignedBins

open scoped BigOperators

theorem pairCountBudgetIffBalancedSubset
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lo hi : ι → ℤ) (total imbalance cap : ℤ)
    (_hlo : ∀ i, 0 ≤ lo i) (_hhi : ∀ i, lo i ≤ hi i)
    (ht : total = ∑ i, (hi i + lo i))
    (hw : imbalance = ∑ i, (hi i - lo i)) :
    (∃ s : Finset ι, ∃ a b : ℤ,
      a = ∑ i, (if i ∈ s then hi i else lo i) ∧
      b = ∑ i, (if i ∈ s then lo i else hi i) ∧
      a * (a - 1) + b * (b - 1) ≤ 2 * cap) ↔
    (∃ s : Finset ι,
      (2 * (∑ i ∈ s, (hi i - lo i)) - imbalance)^2
        ≤ 4 * cap + 2 * total - total^2) := by sorry

end MindUpload.UnalignedBins
