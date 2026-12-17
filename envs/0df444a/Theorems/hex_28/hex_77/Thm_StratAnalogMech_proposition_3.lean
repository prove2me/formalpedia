-- Prove2me | Theorems.hex_28.hex_77.Thm_StratAnalogMech_proposition_3
-- name    : StratAnalogMech.proposition_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:45.301486+00:00
-- url     : https://prove2.me/theorems/28773a14-0484-5faa-a2d6-305e6d88e214
-- title:
--   Proposition 3 — standard auctions analogous to kPA(r) are, up to relabelling, kth-price auctions with a reserve
-- statement:
--   In the single-item environment with $N\ge2$ bidders, let $k\in\{1,\dots,N\}$ and $r\ge0$. A standard auction $X$ is strategically analogous to $k\mathrm{PA}(r)$ if and only if it is strategically equivalent to $k\mathrm{PA}(r')$ for some reserve $r'\ge0$.
--
--   Differences from the source:
--   - encoding: Y = (I ∪ {∅}) × ℝ^I_+, bid spaces {∅} ∪ [a, ∞) → Y = (Unit ⊕ Fin N) × (Fin N → ℝ≥0), bids Bid a = Unit ⊕ Set.Ici a with ∅ = Sum.inl (); reason: Lean encoding of the same sets and σ-algebras
--   - encoding: a_(k), the k-th highest participating bid, = floor if fewer than k participate; ties broken uniformly → kthBid k a b = max_{|S|=k} min_{i∈S} of the bid vector with nonparticipants at the floor; the winner is uniform over highestBidders (uniformOn); reason: bids are at least the floor, so the formula equals the k-th highest participating bid or the floor; same lottery
--   - reading: attention restricted to payoff situations and mixtures with finite expected utility (footnote 2) → FiniteEU (inner integral exists a.e., outer integrand integrable) is required of every payoff situation in comparisons, analogies, equilibria and dominance; deviations with infinite expected utility are not compared; reason: footnote 2 restricts the model to finite expected utilities; the Bochner integral's junk value 0 never enters a comparison
--   - encoding: a standard auction has A_i = [a, ∞) ∪ {∅} (Definition 10) → IsStandardAuction X: measurable bijections e_i : A_i ≃ᵐ Bid a identify the action spaces with the common bid space; (i)–(iii) are stated in these coordinates; reason: every literal standard auction is an instance (e = id) and every instance is isomorphic to one; strategic equivalence and analogy are invariant under such relabelling
--   - reading: 'the vector of expected payments is nonnegative and symmetric' (Definition 10(iii)) → each payment p_i is integrable under Φ(b) and ∫ p_i dΦ(b∘π) = ∫ p_{π i} dΦ(b) for every permutation π; reason: a vector of expected payments is a vector of real numbers; nonnegativity is automatic since payments lie in ℝ_+
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Proposition 3, p. 20

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations
import Definitions.hex_38.hex_b9.Def_StratAnalogMech_Auctions

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-- **Proposition 3** (Feffer and Tokarski, Strategically Analogous Mechanisms,
arXiv:2605.12802v2, Proposition 3, p. 20). A standard auction is strategically analogous to a
`k`-th-price auction with a reserve `r ∈ ℝ_+` if and only if it is strategically equivalent to a
`k`-th-price auction with some reserve `r' ∈ ℝ_+`.

**Formalization Note.** Example 3's environment with `N ≥ 2` bidders; `k ∈ {1, …, N}`; the
standard auction has an arbitrary floor `a ∈ ℝ` (Definition 10). -/
theorem proposition_3 (N : ℕ) (hN : 2 ≤ N) (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (X : Mechanism (auctionEnv N)) (hX : IsStandardAuction X) (r : ℝ) (hr : 0 ≤ r) :
    IsStratAnalogous X (kPA N k r) ↔ ∃ r' : ℝ, 0 ≤ r' ∧ IsStratEquivalent X (kPA N k r') := by sorry

end StratAnalogMech
