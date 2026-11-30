-- Prove2me | Theorems.hex_3e.hex_c9.Thm_Erdos273TopRange_part_4
-- name    : Erdos273TopRange.part_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T02:35:03.513483+00:00
-- url     : https://prove2.me/theorems/3ec91a03-ed60-4cc9-9ae8-cb8a8aed8278
-- title:
--   Erdős 273, top range, part 4 of 14: few shifted-prime divisors for $797$-smooth $M\in[2800000,2925000)$
-- statement:
--   Let $M$ be a natural number with $2800000\le M<2925000$, all of whose prime factors are less than $797$, and which is not one of the values 2827440, 2872800, 2882880, 2910600. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is part 4 of 14 of the smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Erdős problem 273): halving $L=2M$ maps the shifted-prime divisors of $L$ to these $m$, and $M$ with a prime factor at least $797$ are handled separately in the main proof.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Prove2Me mission 'Divisors of the form p-1', top range 4600000 <= L < 8000000), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273TopRange
theorem part_4 (M : ℕ) (hlo : 2800000 ≤ M) (hhi : M < 2925000)
    (hexc : M ∉ ([2827440, 2872800, 2882880, 2910600] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 797) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273TopRange
