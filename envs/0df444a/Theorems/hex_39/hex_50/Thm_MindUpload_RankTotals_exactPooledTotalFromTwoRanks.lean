-- Prove2me | Theorems.hex_39.hex_50.Thm_MindUpload_RankTotals_exactPooledTotalFromTwoRanks
-- name    : MindUpload.RankTotals.exactPooledTotalFromTwoRanks
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T14:38:14.410134+00:00
-- url     : https://prove2.me/theorems/395053d1-0420-505c-9508-d94d7f9969ea
-- title:
--   Exact consistency of a pooled total with two reported order statistics
-- statement:
--   Consider a numerical consistency check for a benchmark that has published two exact order statistics and an exact pooled total, but not the individual results. The results are nonnegative integers between $L$ and $U$; for example, they can be correct-decision counts on the same number of trials per participant in a held-out evaluation. In sorted order the report specifies $q$ at rank $k+1$ and $r$ at rank $k+m+2$, where $L\le q\le r\le U$. There are $k$ results before the first specified value, $m$ between the two, and $n$ after the second. All three block sizes may be zero, and ties are allowed.
--
--   Prove that an integer pooled total $T$ can occur exactly when
--   $$
--   kL + mq + nr + q+r \le T \le kq + mr + nU + q+r.
--   $$
--   Every integer in the interval must be attainable. In the formal statement, the three lists describe the three blocks; their elements may be rearranged within each block to recover the sorted order. The claim presumes that the reports all summarize the same sample and the ranks are integers, not interpolated sample quantiles. It checks numerical compatibility, not generalization or data quality.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace MindUpload.RankTotals

theorem exactPooledTotalFromTwoRanks
    (k m n L q r U T : ℕ) (hL : L ≤ q) (hq : q ≤ r) (hU : r ≤ U) :
    (∃ x y z : List ℕ, x.length = k ∧ y.length = m ∧ z.length = n ∧
      x.sum + y.sum + z.sum + q + r = T ∧
      (∀ v ∈ x, L ≤ v ∧ v ≤ q) ∧
      (∀ v ∈ y, q ≤ v ∧ v ≤ r) ∧
      (∀ v ∈ z, r ≤ v ∧ v ≤ U)) ↔
    k*L + m*q + n*r + q + r ≤ T ∧ T ≤ k*q + m*r + n*U + q + r := by sorry

end MindUpload.RankTotals
