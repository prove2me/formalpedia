-- Prove2me | Theorems.hex_0d.hex_88.Thm_ssc_binomial_tail
-- name    : ssc_binomial_tail
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:18.044133+00:00
-- url     : https://prove2.me/theorems/0d88ed64-c4ea-596d-aa0b-d7d5e52fcf42
-- title:
--   An exponential upper bound on the partial sum of binomial coefficients
-- statement:
--   For $0<h\le n$, the number of subsets of $[n]$ of size at most $h$ is strictly less than $(6n/h)^h$. The proof evaluates the binomial generating function at $h/n$.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.3, entropy bound, p. 7

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic

theorem ssc_binomial_tail (n h : ℕ) (hh : 0 < h) (hn : h ≤ n) :
    (((Finset.range (h+1)).sum (fun j => n.choose j) : ℕ) : ℝ) < (6 * n / h : ℝ)^h := by sorry
