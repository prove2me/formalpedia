-- Prove2me | Theorems.hex_30.hex_41.Thm_AnonPricingLarge_split_demand_comparison
-- name    : AnonPricingLarge.split_demand_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:27:41.976137+00:00
-- url     : https://prove2.me/theorems/30410dc9-55ab-5310-80c8-90a127362006
-- title:
--   Expected capped sales under independent buyer splitting
-- statement:
--   At a fixed price, group $i$ has an original acceptance probability $p_i$ and a finite list of split acceptance probabilities $q_{ij}$. All decisions within each market are independent. Suppose $0\le t\le1$ and $t\sum_j q_{ij}\le p_i$ for each group. Writing $X$ for the number of original acceptances and $Y$ for the number after splitting, every supply $k$ satisfies
--   $$t\,\mathbb E[\min(k,Y)]\le\mathbb E[\min(k,X)].$$
--
--   Taking $t$ equal to the reciprocal of the per-group comparison factor gives the expected-sales comparison required in Lemma 4. **Formalization Note.** Each finite Bernoulli expectation is written by conditioning successively on acceptance and rejection.
-- source:
--   Y. Jin and Y. Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Lemma 4, pp. 10–11, final expected-sales comparison. This is an auxiliary result for that step, derived from the per-group mean inequality without assuming an ordering of availability probabilities.

import Mathlib

theorem AnonPricingLarge.split_demand_comparison (k : ℕ) (gs : List (ℝ × List ℝ)) (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hp : ∀ g ∈ gs, g.1 ∈ Set.Icc 0 1)
    (hq : ∀ g ∈ gs, ∀ q ∈ g.2, q ∈ Set.Icc 0 1)
    (hmean : ∀ g ∈ gs, t*g.2.sum ≤ g.1) :
    t * (gs.flatMap Prod.snd).foldr (fun p f m => (1-p)*f m + p*f (m+1)) (fun m => ((min k m : ℕ) : ℝ)) 0 ≤
    (gs.map Prod.fst).foldr (fun p f m => (1-p)*f m + p*f (m+1)) (fun m => ((min k m : ℕ) : ℝ)) 0 := by sorry
