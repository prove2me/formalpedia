-- Prove2me | Theorems.hex_40.hex_9a.Thm_AuctionsExperiments_claim_1
-- name    : AuctionsExperiments.claim_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:55.967822+00:00
-- url     : https://prove2.me/theorems/409a2bc3-6e2d-5901-87fb-5ef415d98b52
-- title:
--   Claim 1 (proof of Theorem 1) — p_i/p_1 at the quantile of a bid is larger at the higher state
-- statement:
--   In the baseline model ($n\ge2$, MLRP of $(F_\theta)$), let $\psi$ be a standard auction with a symmetric monotone equilibrium $(b^\psi_\theta)$ whose bid distributions satisfy the MLRP. For states $\theta>\theta'$ in $\Theta$ and a bid $b$ with $b^\psi_\theta(\underline v_\theta)<b<b^\psi_{\theta'}(\overline v_{\theta'})$, and every rank $i$: $\frac{p_i(x_\theta)}{p_1(x_\theta)}\ge\frac{p_i(x_{\theta'})}{p_1(x_{\theta'})}$, where $x_\theta=F_\theta((b^\psi_\theta)^{-1}(b))$ is the value quantile of $b$ at $\theta$.
--
--   Differences from the source:
--   - encoding: bids and conditioning written in value quantiles x = F_θ(v); b^ψ_θ(0), b^ψ_θ(1) → value parametrization: quantile of b is F_θ((b^ψ_θ)^{-1}(b)) = E.cdf θ (leftInv E β θ b); b^ψ_θ(0) = β θ (v̲_θ), b^ψ_θ′(1) = extBid at v̄_θ′; reason: Appendix A: the quantile parametrization is a proof device; values and quantiles correspond bijectively on the interior
--   - encoding: ranks i = 1, …, n → ranks are Fin n, counted from 0 (Lean rank i = paper rank i + 1); reason: indexing convention only
--   - encoding: standard auction: payments increasing, symmetric, ψ_ℓ = 0 when b_(ℓ) = 0 → IsStandardAuction also requires each ψ_ℓ measurable (monotone symmetric functions on ℝ^n need not be Borel); reason: expected payments must be defined; every payment rule used in the paper is measurable
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: (G^ψ_θ) satisfies the MLRP (the MLRP is defined on p. 8 through densities) → FamilyMLRP: G_θ′ ≤_lr G_θ for all θ > θ′ in Θ, with densities w.r.t. a common dominating measure (Shaked–Shanthikumar 1.C); reason: bid distributions need not have Lebesgue densities; requiring one would exclude equilibria
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, proof of Theorem 1, Claim 1, p. 30

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Claim 1 in the proof of Theorem 1 (arXiv:2609.21168v1, p. 30). Under the hypotheses of
Theorem 1 on `ψ`, for states `θ > θ'` and a bid `b ∈ (b^ψ_θ(v_low θ), b^ψ_θ'(v_high θ'))`, for
every rank `i`, `p_i(x_θ)/p_1(x_θ) ≥ p_i(x_θ')/p_1(x_θ')`, where `x_θ = F_θ((b^ψ_θ)⁻¹(b))` is
the value quantile of the bid `b` at `θ`. -/
theorem claim_1 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ) (tb : TieBreak n)
    (β : ℝ → ℝ → ℝ) (hβ : IsSymMonoEq E n ψ tb β) (hG : FamilyMLRP E.Θ (bidLaw E β))
    (θ θ' : ℝ) (hθ : θ ∈ E.Θ) (hθ' : θ' ∈ E.Θ) (hlt : θ' < θ) (b : ℝ)
    (hb₁ : β θ (E.vlo θ) < b) (hb₂ : (b : EReal) < extBid E β θ' (E.vhi θ')) (i : Fin n) :
    rankProb n i (E.cdf θ' (leftInv E β θ' b)) /
        rankProb n ⟨0, by omega⟩ (E.cdf θ' (leftInv E β θ' b)) ≤
      rankProb n i (E.cdf θ (leftInv E β θ b)) /
        rankProb n ⟨0, by omega⟩ (E.cdf θ (leftInv E β θ b)) := by sorry

end AuctionsExperiments
