-- Prove2me | Theorems.hex_1e.hex_d5.Thm_AuctionsExperiments_proposition_2
-- name    : AuctionsExperiments.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:24.848696+00:00
-- url     : https://prove2.me/theorems/1ed5384a-8b20-5193-942f-96a5351c8d88
-- title:
--   Proposition 2 — G^kth is more accurate than G^(k+1)th when the latter satisfies the MLRP
-- statement:
--   In the baseline model ($n\ge2$, MLRP of $(F_\theta)$), for $k=1,\dots,n-1$: if the $(k+1)$-th-price auction has a symmetric monotone equilibrium whose bid distributions $(G^{(k+1)th}_\theta)$ satisfy the MLRP, then (for every tie-breaking rule) the $k$-th-price auction has a symmetric monotone equilibrium, and the bid distributions $G^{kth}$ of every such equilibrium are more accurate than $G^{(k+1)th}$.
--
--   Differences from the source:
--   - reading: “the bid distribution G^kth under the kth-price auction” → existence of a kth-price equilibrium for every tie-breaking rule, and the accuracy claim for every such equilibrium; reason: the proposition presupposes the kth-price equilibrium (constructed in Appendix A.4)
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: (G^ψ_θ) satisfies the MLRP (the MLRP is defined on p. 8 through densities) → FamilyMLRP: G_θ′ ≤_lr G_θ for all θ > θ′ in Θ, with densities w.r.t. a common dominating measure (Shaked–Shanthikumar 1.C); reason: bid distributions need not have Lebesgue densities; requiring one would exclude equilibria
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Proposition 2, p. 18

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition 2 (arXiv:2609.21168v1, p. 18). For `k = 1, …, n − 1`: if the `(k+1)`-th-price
auction has a symmetric monotone equilibrium whose bid distributions satisfy the MLRP, then for
every tie-breaking rule the `k`-th-price auction has a symmetric monotone equilibrium, and the
bid distributions `G^kth` of every such equilibrium are more accurate than `G^(k+1)th`. -/
theorem proposition_2 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k < n) (tb : TieBreak n) (β : ℝ → ℝ → ℝ)
    (hβ : IsSymMonoEq E n (kthPrice n (k + 1)) tb β) (hG : FamilyMLRP E.Θ (bidLaw E β)) :
    ∀ tbk : TieBreak n, (∃ βk : ℝ → ℝ → ℝ, IsSymMonoEq E n (kthPrice n k) tbk βk) ∧
      ∀ βk : ℝ → ℝ → ℝ, IsSymMonoEq E n (kthPrice n k) tbk βk →
        MoreAccurate E.Θ (bidLaw E βk) (bidLaw E β) := by sorry

end AuctionsExperiments
