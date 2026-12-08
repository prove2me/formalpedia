-- Prove2me | Theorems.hex_12.hex_f2.Thm_MindUpload_SignFlipInterval_exactTailCountChangeFromOneUncertainPair
-- name    : MindUpload.SignFlipInterval.exactTailCountChangeFromOneUncertainPair
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T14:39:36.066196+00:00
-- url     : https://prove2.me/theorems/12f27572-5366-56bf-8a7d-1ef5fe7ad24d
-- title:
--   Exact sensitivity of a one-sided sign-flip test to one uncertain paired difference
-- statement:
--   An experiment compares two models using paired differences. All but one observed difference are known exactly; their sum is $A$. The remaining observed difference $t$ is known only to be an integer in $[L,U]$. For a given completion $t$, use the sum of all observed differences as the test statistic. Enumerate every sign assignment, counting both signs separately even when they give the same score. Let $s_i$ be the signed sums over the fully observed pairs, indexed by assignments rather than by distinct scores. The one-sided inclusive upper-tail count $N(t)$ counts both $s_i+t$ and $s_i-t$ when they are at least the observed sum $A+t$. The exact randomization tail fraction is $N(t)$ divided by twice the number of assignments for the fully observed pairs.
--
--   Prove that the minimum and maximum tail counts over all completions are attained at $U$ and $L$, respectively, and that the exact change is
--   $$N(L)-N(U)=\#\{i:A+2L\le s_i<A+2U\}.$$
--   In particular, ties at the lower endpoint are included in the change count, but ties at the upper endpoint are not. For example, if the two fully observed differences are $2$ and $1$ and $t\in[-1,1]$, the tail fraction can range from $1/8$ to $3/8$. This is a deterministic audit of how a bounded value can change an exact test. It does not justify sign-flip exchangeability, estimate the missing difference, or cover a two-sided or studentized statistic.
-- source:
--   https://mind-upload.com/history.html

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

namespace MindUpload.SignFlipInterval

theorem exactTailCountChangeFromOneUncertainPair {n : ℕ} (score : Fin n → ℤ)
    (A L U : ℤ) (hLU : L ≤ U) :
    let count := fun t : ℤ =>
      (Finset.univ.filter (fun i => A+t ≤ score i+t)).card +
      (Finset.univ.filter (fun i => A+t ≤ score i-t)).card
    let crossing :=
      (Finset.univ.filter (fun i => A+2*L ≤ score i ∧ score i < A+2*U)).card
    (∀ t, L ≤ t → t ≤ U → count U ≤ count t ∧ count t ≤ count L) ∧
    count L = count U + crossing := by sorry

end MindUpload.SignFlipInterval
