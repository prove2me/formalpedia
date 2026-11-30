-- Prove2me | Theorems.hex_0e.hex_6c.Thm_Erdos273TopRange_part_7
-- name    : Erdos273TopRange.part_7
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T02:35:00.689833+00:00
-- url     : https://prove2.me/theorems/0e6ca463-d62b-56ec-b25e-3d555a2b11e2
-- title:
--   Erdős 273, top range, part 7 of 14: few shifted-prime divisors for $797$-smooth $M\in[3175000,3300000)$
-- statement:
--   Let $M$ be a natural number with $3175000\le M<3300000$, all of whose prime factors are less than $797$, and which is not one of the values 3175200, 3187800, 3213000, 3215520, 3243240, 3255840, 3276000, 3298680. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is part 7 of 14 of the smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Erdős problem 273): halving $L=2M$ maps the shifted-prime divisors of $L$ to these $m$, and $M$ with a prime factor at least $797$ are handled separately in the main proof.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Prove2Me mission 'Divisors of the form p-1', top range 4600000 <= L < 8000000), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273TopRange
theorem part_7 (M : ℕ) (hlo : 3175000 ≤ M) (hhi : M < 3300000)
    (hexc : M ∉ ([3175200, 3187800, 3213000, 3215520, 3243240, 3255840, 3276000, 3298680] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 797) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273TopRange
