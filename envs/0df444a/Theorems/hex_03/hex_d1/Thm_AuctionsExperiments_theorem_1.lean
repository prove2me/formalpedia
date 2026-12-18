-- Prove2me | Theorems.hex_03.hex_d1.Thm_AuctionsExperiments_theorem_1
-- name    : AuctionsExperiments.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:56.796006+00:00
-- url     : https://prove2.me/theorems/03d15b2c-c262-5385-91ad-563d9b11c274
-- title:
--   Theorem 1 — first-price bids are more accurate than the bids of any standard auction with MLRP bids
-- statement:
--   In the baseline model of Section 2 ($n\ge2$ buyers who know $\theta$; values i.i.d. $F_\theta$ given $\theta$, each $F_\theta$ supported on $I_\theta=[\underline v_\theta,\overline v_\theta)\subseteq\mathbb R_+$ with a continuous, strictly positive density on the interior; $(F_\theta)$ satisfying the MLRP), let $\psi$ be any standard auction and $(b^\psi_\theta)$ any symmetric monotone equilibrium of $\psi$ whose bid distributions $(G^\psi_\theta)$ satisfy the MLRP, and let $(b^{1st}_\theta)$ be any symmetric monotone equilibrium of the first-price auction (any tie-breaking rules). Then $G^{1st}$ is more accurate than $G^\psi$: $(G^{1st}_\theta)^{-1}(G^\psi_\theta(b))\ge(G^{1st}_{\theta'})^{-1}(G^\psi_{\theta'}(b))$ for all $\theta>\theta'$ in $\Theta$ and all $b\in\mathbb R_+$.
--
--   Differences from the source:
--   - encoding: standard auction: payments increasing, symmetric, ψ_ℓ = 0 when b_(ℓ) = 0 → IsStandardAuction also requires each ψ_ℓ measurable (monotone symmetric functions on ℝ^n need not be Borel); reason: expected payments must be defined; every payment rule used in the paper is measurable
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: (G^ψ_θ) satisfies the MLRP (the MLRP is defined on p. 8 through densities) → FamilyMLRP: G_θ′ ≤_lr G_θ for all θ > θ′ in Θ, with densities w.r.t. a common dominating measure (Shaked–Shanthikumar 1.C); reason: bid distributions need not have Lebesgue densities; requiring one would exclude equilibria
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Theorem 1, p. 16

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Theorem 1 (arXiv:2609.21168v1, p. 16). In the baseline model (values i.i.d. `F_θ` given `θ`,
support/density assumptions and MLRP of `(F_θ)`, `n ≥ 2` buyers who know `θ`), for every
standard auction `ψ`, every symmetric monotone equilibrium `β` of `ψ` whose bid distributions
`(G^ψ_θ)` satisfy the MLRP, and every symmetric monotone equilibrium `β₁` of the first-price
auction (under any tie-breaking rules), the first-price bid distributions `G^1st` are more
accurate than `G^ψ`. -/
theorem theorem_1 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    (hG : FamilyMLRP E.Θ (bidLaw E β)) :
    MoreAccurate E.Θ (bidLaw E β₁) (bidLaw E β) := by sorry

end AuctionsExperiments
