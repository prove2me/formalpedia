-- Prove2me | Theorems.hex_42.hex_08.Thm_Erdos273MidSlices_slice_1
-- name    : Erdos273MidSlices.slice_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-29T12:16:00.843599+00:00
-- url     : https://prove2.me/theorems/42087803-b19e-5f98-8a10-054ad6b25951
-- title:
--   Few shifted-prime divisors for $457$-smooth $M\in[982800,1386000)$
-- statement:
--   Let $M$ be a natural number with $982800\le M<1386000$, all of whose prime factors are less than $457$, and which is not one of the values 982800, 1081080, 1108800, 1113840, 1247400, 1285200, 1375920. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is one of four slices of the smooth case in the proof of `LL_Novelty1615Count.leaf_candidate_count_mid` (write $L=2M$; a divisor $d=p-1$ of $L$ with $p\ge5$ prime gives the divisor $m=d/2$ of $M$ with $2m+1=p$). The excluded values are exactly the halves of the listed exceptions of that mission lying in this slice; for each of them the count is at least $100$, so the statement is sharp. The slices split $[982800,2300000)$ so that each finite check fits the verification time limit.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_mid (Prove2Me mission 'Divisors of the form p-1: fewer than 100 for 1965600 <= L < 4600000 off an explicit list of 33 values'), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273MidSlices
theorem slice_1 (M : ℕ) (hlo : 982800 ≤ M) (hhi : M < 1386000)
    (hexc : M ∉ ([982800, 1081080, 1108800, 1113840, 1247400, 1285200, 1375920] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 457) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273MidSlices
