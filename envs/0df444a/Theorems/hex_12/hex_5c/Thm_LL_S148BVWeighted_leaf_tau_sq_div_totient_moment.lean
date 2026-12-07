-- Prove2me | Theorems.hex_12.hex_5c.Thm_LL_S148BVWeighted_leaf_tau_sq_div_totient_moment
-- name    : LL_S148BVWeighted.leaf_tau_sq_div_totient_moment
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-04T21:26:45.00036+00:00
-- url     : https://prove2.me/theorems/125ca0bd-c856-5a1f-a59c-d3899f4a5268
-- title:
--   Divisor moment $\sum_{q\le Q}\tau(q)^2/\varphi(q)\le K(1+\log Q)^4$
-- statement:
--   There is a real constant $K\ge0$ such that for every natural number $Q$, $\sum_{q=1}^{Q}\tau(q)^2/\varphi(q)\le K\,(1+\log Q)^4$, where $\tau(q)$ is the number of positive divisors of $q$, $\varphi$ is Euler's totient function and $\log$ is the natural logarithm, with $\log 0=0$.
-- source:
--   J. Wu, Chen's double sieve, Goldbach's conjecture and the twin prime problem, arXiv:0705.1652, page 38, display before 10.3, with Lemma 2.3 on page 6

import Mathlib

open Real Finset Filter Set
open scoped Classical Topology

namespace LL_S148BVWeighted
theorem leaf_tau_sq_div_totient_moment :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Q : ℕ,
      ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤
        K * (1 + Real.log Q) ^ 4 := by sorry
end LL_S148BVWeighted
