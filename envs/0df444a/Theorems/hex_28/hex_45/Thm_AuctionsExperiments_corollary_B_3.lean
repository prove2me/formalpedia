-- Prove2me | Theorems.hex_28.hex_45.Thm_AuctionsExperiments_corollary_B_3
-- name    : AuctionsExperiments.corollary_B_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:20.494342+00:00
-- url     : https://prove2.me/theorems/28453920-5bca-5610-bdb1-adbf4b67036f
-- title:
--   Corollary B.3 — correlated values: H^1st beats H^2nd in monotone problems for any K
-- statement:
--   In the correlated-type setting of Section 5.3, with the prior of $\theta$ carried by a compact $\Theta_0$, assume $(\theta,(b^{2nd}_\theta(v_i))_{i=1}^n)$ is affiliated (for jointly measurable symmetric monotone equilibria of the first- and second-price auctions). Then for any $K\subseteq\{1,\dots,n\}$, $U(D,H^{1st})\ge U(D,H^{2nd})$ for every monotone decision problem $D$ over $\Theta_0$, where $H_\theta$ is the conditional law of the bid order statistics $(b_{(k)})_{k\in K}$ given $\theta$ and the prior is the $\theta$-marginal.
--
--   Differences from the source:
--   - reading: (θ, v) admits a density and is affiliated; given θ, v exchangeable with a continuously differentiable joint density strictly positive on its support I_θ^n → CorrelatedValues: Lebesgue density p(θ, v), MTP₂, exchangeable, positive on I_θ^n and zero off it on the state set Θ (positive finite marginal), C¹ on I_θ^n, finite; reason: the paper’s assumptions; conditional laws given θ are only defined on Θ
--   - encoding: u continuously differentiable with ∂₁u ≥ κ > 0 → ContDiff ℝ 1 u on ℝ^n and κ ≤ fderiv u w e₀ on ℝ^n_+; reason: a C¹ function on the closed orthant extends to a C¹ function on ℝ^n
--   - encoding: expected payoff conditional on v_i = v → payoff integrals under the normalized conditional density of v_{−i} given (θ, v_i = v); reason: the conditional expectation of the paper
--   - encoding: bidding functions b^2nd_θ(v_i) → hypothesis that (θ, v) ↦ b_θ(v) is jointly measurable; reason: the joint law of (θ, bids) is only defined for a measurable selection
--   - reading: “affiliated” (Milgrom–Weber) → Affiliated: an MTP₂ density with respect to a product of σ-finite measures on the coordinates; reason: bids need not have Lebesgue densities
--   - reading: compact state space Θ (Online Appendix B.1 preamble) → a compact Θ₀ with prior(Θ₀ᶜ) = 0, D a monotone decision problem over Θ₀; reason: the standing assumption of B.1 applied to the θ-marginal
--   - encoding: U(D, G) = max over σ : ℝ^n_+ → A → supremum over measurable σ : ℝ^n → ℝ with values in A; reason: attainment is not part of the claim; measurability makes the expectation defined
--   - encoding: K ⊆ {1, …, n} → K : Finset (Fin n), ranks from 0; reason: indexing convention
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
-- source:
--   arXiv:2609.21168v1, Online Appendix, Corollary B.3, p. 3 (PDF 48)

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_e6.hex_68.Def_AuctionsExperiments_Payoff
import Definitions.hex_56.hex_0e.Def_AuctionsExperiments_Affiliation
import Definitions.hex_9d.hex_97.Def_AuctionsExperiments_Interdep
import Definitions.hex_34.hex_31.Def_AuctionsExperiments_Correlated

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Corollary B.3 (arXiv:2609.21168v1, Online Appendix p. 3 = PDF 48). In the correlated-type
setting of Section 5.3 (prior of `θ` carried by a compact `Θ₀`), assume
`(θ, (b^2nd_θ(v_i))_{i=1}^n)` is affiliated. Then for any set `K` of ranks,
`U(D, H^1st) ≥ U(D, H^2nd)` for every monotone decision problem `D`, where `H_θ` is the
conditional law of `(b_(k))_{k ∈ K}`. -/
theorem corollary_B_3 (n : ℕ) [NeZero n] (hn : 2 ≤ n) (C : CorrelatedValues n)
    (tb₁ tb₂ : TieBreak n) (β₁ β₂ : ℝ → ℝ → ℝ) (h₁ : C.IsEq (kthPrice n 1) tb₁ β₁)
    (h₂ : C.IsEq (kthPrice n 2) tb₂ β₂) (hmeas₁ : Measurable (fun z : ℝ × ℝ => β₁ z.1 z.2))
    (hmeas₂ : Measurable (fun z : ℝ × ℝ => β₂ z.1 z.2)) (haff : Affiliated (C.jointBids β₂))
    (Θ₀ : Set ℝ) (hΘ₀ : IsCompact Θ₀) (hprior : C.prior Θ₀ᶜ = 0) (D : MonotoneDP Θ₀)
    (K : Finset (Fin n)) :
    valueOfInfo D C.prior (C.orderLaw β₂ K) ≤ valueOfInfo D C.prior (C.orderLaw β₁ K) := by sorry

end AuctionsExperiments
