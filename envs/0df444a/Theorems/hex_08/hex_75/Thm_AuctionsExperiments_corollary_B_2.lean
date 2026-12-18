-- Prove2me | Theorems.hex_08.hex_75.Thm_AuctionsExperiments_corollary_B_2
-- name    : AuctionsExperiments.corollary_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:37.578052+00:00
-- url     : https://prove2.me/theorems/0875b3ad-9668-512e-b072-2e5b87d65402
-- title:
--   Corollary B.2 — imperfect observation: H^1st beats H^ψ in concave monotone problems for any K
-- statement:
--   In the setting of Section 5.2, with the prior of $\theta$ carried by a compact $\Theta_0$, suppose (i) $(\theta,\xi,(b_i))$ is affiliated under both a symmetric monotone equilibrium of the first-price auction and one of some standard auction $\psi$ (both jointly measurable), and (ii) $(v_i)$ and $\theta$ are independent conditional on $\xi$. Then for any $K\subseteq\{1,\dots,n\}$, $U(D,H^{1st})\ge U(D,H^\psi)$ for every concave monotone decision problem $D$ over $\Theta_0$, where $H_\theta$ is the conditional law of the bid order statistics $(b_{(k)})_{k\in K}$ given $\theta$ and the prior is the $\theta$-marginal.
--
--   Differences from the source:
--   - reading: the joint distribution of (θ, ξ, v_1, …, v_n) admits a density; conditional on ξ the v_i are i.i.d. with density f_ξ → ImperfectObs: a Lebesgue density p(θ, ξ, v), with ∫ p dθ = g(ξ) ∏ f_ξ(v_i) for every (ξ, v); reason: a density version with the conditional-i.i.d. factorization everywhere exists whenever it holds almost everywhere
--   - encoding: states θ ∈ Θ and conditional laws given θ → S.Θ = states with 0 < marginal density < ∞; G_θ = conditional law of bidder 1’s bid computed from p; reason: conditional laws are only defined there
--   - encoding: bidding functions b_ξ(v_i) → hypotheses that (ξ, v) ↦ b_ξ(v) is jointly measurable; reason: the bid distributions G_θ and the joint law of bids are only defined for a measurable selection
--   - reading: “affiliated” (Milgrom–Weber) → Affiliated: an MTP₂ density with respect to a product of σ-finite measures on the coordinates; reason: bids need not have Lebesgue densities; with Lebesgue reference measures this is Milgrom–Weber affiliation
--   - reading: compact state space Θ (Online Appendix B.1 preamble) → a compact Θ₀ with prior(Θ₀ᶜ) = 0, D a monotone decision problem over Θ₀; reason: the standing assumption of B.1 applied to the θ-marginal
--   - encoding: (v_i) and θ independent conditional on ξ → p(θ, ξ, v) = k(θ, ξ) ∏ f_ξ(v_i) for some k; reason: the factorization of the joint density that expresses conditional independence given the i.i.d. structure
--   - encoding: concave monotone decision problem: A an interval, u(·, θ) strictly concave → MonotoneDP with IsConcave: A = [a₀, a₁], u(·, θ) strictly concave on A; reason: a monotone decision problem’s interval action set is compact
--   - encoding: U(D, G) = max over σ : ℝ^n_+ → A → supremum over measurable σ : ℝ^n → ℝ with values in A; reason: attainment is not part of the claim; measurability makes the expectation defined
--   - encoding: K ⊆ {1, …, n} → K : Finset (Fin n), ranks from 0; reason: indexing convention
--   - encoding: standard auction: payments increasing, symmetric, ψ_ℓ = 0 when b_(ℓ) = 0 → IsStandardAuction also requires each ψ_ℓ measurable (monotone symmetric functions on ℝ^n need not be Borel); reason: expected payments must be defined; every payment rule used in the paper is measurable
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
-- source:
--   arXiv:2609.21168v1, Online Appendix, Corollary B.2, p. 3 (PDF 48)

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_e6.hex_68.Def_AuctionsExperiments_Payoff
import Definitions.hex_56.hex_0e.Def_AuctionsExperiments_Affiliation
import Definitions.hex_81.hex_88.Def_AuctionsExperiments_ImperfectObs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Corollary B.2 (arXiv:2609.21168v1, Online Appendix p. 3 = PDF 48). In the setting of
Section 5.2 (prior of `θ` carried by a compact `Θ₀`), suppose (i) `(θ, ξ, (b_i))` is affiliated
under both the first-price auction and some standard auction `ψ`, and (ii) `(v_i)` and `θ` are
independent conditional on `ξ`. Then for any set `K` of ranks, `U(D, H^1st) ≥ U(D, H^ψ)` for every
concave monotone decision problem `D`, where `H_θ` is the conditional law of `(b_(k))_{k ∈ K}`. -/
theorem corollary_B_2 (n : ℕ) [NeZero n] (hn : 2 ≤ n) (S : ImperfectObs n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ) (tb₁ tb : TieBreak n)
    (β₁ β : ℝ → ℝ → ℝ) (h₁ : S.IsEq (kthPrice n 1) tb₁ β₁) (h : S.IsEq ψ tb β)
    (hmeas₁ : Measurable (fun z : ℝ × ℝ => β₁ z.1 z.2))
    (hmeas : Measurable (fun z : ℝ × ℝ => β z.1 z.2))
    (haff₁ : Affiliated (S.jointBids β₁)) (haff : Affiliated (S.jointBids β))
    (hind : ∃ k : ℝ → ℝ → ℝ≥0∞, ∀ (θ ξ : ℝ) (v : Fin n → ℝ),
      S.p θ ξ v = k θ ξ * ∏ i, ENNReal.ofReal (S.sig.f ξ (v i)))
    (Θ₀ : Set ℝ) (hΘ₀ : IsCompact Θ₀) (hprior : S.prior Θ₀ᶜ = 0) (D : MonotoneDP Θ₀)
    (hD : D.IsConcave) (K : Finset (Fin n)) :
    valueOfInfo D S.prior (S.orderLaw β K) ≤ valueOfInfo D S.prior (S.orderLaw β₁ K) := by sorry

end AuctionsExperiments
