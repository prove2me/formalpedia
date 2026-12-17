-- Prove2me | Theorems.hex_44.hex_65.Thm_StratAnalogMech_corollary_2
-- name    : StratAnalogMech.corollary_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:30.797978+00:00
-- url     : https://prove2.me/theorems/44657b88-bbe4-5743-abf8-2923e974d453
-- title:
--   Corollary 2 — kth- and k′th-price auctions with reserves are never analogous for k ≠ k′
-- statement:
--   In the single-item environment with $N\ge2$ bidders, for $k\neq k'$ in $\{1,\dots,N\}$ and any reserves $r,r'\ge0$, $k\mathrm{PA}(r)$ is not strategically analogous to $k'\mathrm{PA}(r')$.
--
--   Differences from the source:
--   - encoding: Y = (I ∪ {∅}) × ℝ^I_+, bid spaces {∅} ∪ [a, ∞) → Y = (Unit ⊕ Fin N) × (Fin N → ℝ≥0), bids Bid a = Unit ⊕ Set.Ici a with ∅ = Sum.inl (); reason: Lean encoding of the same sets and σ-algebras
--   - encoding: a_(k), the k-th highest participating bid, = floor if fewer than k participate; ties broken uniformly → kthBid k a b = max_{|S|=k} min_{i∈S} of the bid vector with nonparticipants at the floor; the winner is uniform over highestBidders (uniformOn); reason: bids are at least the floor, so the formula equals the k-th highest participating bid or the floor; same lottery
--   - reading: attention restricted to payoff situations and mixtures with finite expected utility (footnote 2) → FiniteEU (inner integral exists a.e., outer integrand integrable) is required of every payoff situation in comparisons, analogies, equilibria and dominance; deviations with infinite expected utility are not compared; reason: footnote 2 restricts the model to finite expected utilities; the Bochner integral's junk value 0 never enters a comparison
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Corollary 2, p. 21

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations
import Definitions.hex_38.hex_b9.Def_StratAnalogMech_Auctions

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-- **Corollary 2** (Feffer and Tokarski, Strategically Analogous Mechanisms,
arXiv:2605.12802v2, Corollary 2, p. 21). For `k ≠ k'`, no `k`-th-price auction with a reserve is
strategically analogous to any `k'`-th-price auction with a reserve.

**Formalization Note.** Example 3's environment with `N ≥ 2` bidders; `k, k' ∈ {1, …, N}`;
reserves `r, r' ∈ ℝ_+`. -/
theorem corollary_2 (N : ℕ) (hN : 2 ≤ N) (k k' : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hk'1 : 1 ≤ k') (hk'N : k' ≤ N) (hkk' : k ≠ k') (r r' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    ¬ IsStratAnalogous (kPA N k r) (kPA N k' r') := by sorry

end StratAnalogMech
