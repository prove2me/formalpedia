-- Prove2me | Theorems.hex_1a.hex_aa.Thm_collatz_nonmerging_distinct_syracuse_prefix_drift_count
-- name    : collatz_nonmerging_distinct_syracuse_prefix_drift_count
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-11-30T21:34:34.186013+00:00
-- url     : https://prove2.me/theorems/1aaac8d6-7481-5ab9-b45a-36f082dd7304
-- title:
--   A ninth-power upper bound on nonpositive-drift prefixes of a nonmerging orbit
-- statement:
--   Let $C$ be the ordinary Collatz map and $T$ the Syracuse map. Suppose $n\ge7$ is odd and no positive integer smaller than $n$ has an ordinary orbit point in common with $n$. From any $y=T^{s+1}(n)$ consider a nonempty prefix $y,T(y),\ldots,T^{L-1}(y)$ of distinct values. For $0\le k<L$ put $K_k=\sum_{i=0}^{k-1}v_2(3T^i(y)+1)$ and let $E_L$ count the indices for which $3^k\le2^{K_k}$. Then
--   $$(n-1+E_L)^9(n-6)\le y^9\bigl(n-6+6\lceil L/2\rceil\bigr).$$
--   In particular, along any injective tail and with $n,y$ fixed, the number of prefixes with $3^k/2^{K_k}\le1$ is $O(L^{1/9})$. The inequality also applies before the first repeat of a trajectory that eventually cycles.
-- source:
--   Derived from the distinct coprime Syracuse prefix estimate https://prove2.me/theorems/e43c05da-e39f-4490-9e1d-149fb3e6a999 and the embedding of Syracuse iterates in ordinary orbits https://prove2.me/theorems/9ee87804-6ee2-4f12-8594-d5f791166dc2. The explicit ninth-power counting estimate follows by a paired product bound and injectivity.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem collatz_nonmerging_distinct_syracuse_prefix_drift_count (n s L : ℕ) (hn : 7 ≤ n) (hodd : ¬ Even n)
    (hno : ¬ ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k)
    (hL : 0 < L)
    (hinj : let y := syracuseStep^[s+1] n
      Set.InjOn (fun i : ℕ => syracuseStep^[i] y) {i | i < L}) :
    let y := syracuseStep^[s+1] n
    let count := ((Finset.range L).filter fun k =>
      3^k ≤ 2^((Finset.range k).sum fun i => (3*syracuseStep^[i] y+1).factorization 2)).card
    (n-1+count)^9*(n-6) ≤ y^9*(n-6+6*((L+1)/2)) := by sorry
