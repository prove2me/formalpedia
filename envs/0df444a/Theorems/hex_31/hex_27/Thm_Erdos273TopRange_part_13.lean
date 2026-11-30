-- Prove2me | Theorems.hex_31.hex_27.Thm_Erdos273TopRange_part_13
-- name    : Erdos273TopRange.part_13
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T02:35:00.76216+00:00
-- url     : https://prove2.me/theorems/312791d0-2a25-5ecd-a924-4ee5288be963
-- title:
--   Erdős 273, top range, part 13 of 14: few shifted-prime divisors for $797$-smooth $M\in[3800000,3900000)$
-- statement:
--   Let $M$ be a natural number with $3800000\le M<3900000$, all of whose prime factors are less than $797$, and which is not one of the values 3800160, 3810240, 3825360, 3830400, 3843840, 3855600, 3880800, 3898440. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is part 13 of 14 of the smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Erdős problem 273): halving $L=2M$ maps the shifted-prime divisors of $L$ to these $m$, and $M$ with a prime factor at least $797$ are handled separately in the main proof.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Prove2Me mission 'Divisors of the form p-1', top range 4600000 <= L < 8000000), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273TopRange
theorem part_13 (M : ℕ) (hlo : 3800000 ≤ M) (hhi : M < 3900000)
    (hexc : M ∉ ([3800160, 3810240, 3825360, 3830400, 3843840, 3855600, 3880800, 3898440] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 797) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273TopRange
