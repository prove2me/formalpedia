-- Prove2me | Theorems.hex_18.hex_f1.Thm_AuctionsExperiments_claim_A_4
-- name    : AuctionsExperiments.claim_A_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:59.750611+00:00
-- url     : https://prove2.me/theorems/18f14450-cb91-5124-aba1-ba88b71ab045
-- title:
--   Generalized claim of Appendix A.4 — kth-price bids beat any winner-pays auction ψ₁ = Σ_{i≥k} β_i b_(i) with MLRP bids
-- statement:
--   In the baseline model ($n\ge2$, MLRP of $(F_\theta)$), let $1\le k\le n-1$ and let $\psi$ be the auction with $\psi_1=\sum_{i\ge k}\beta_ib_{(i)}$ for a nonzero $\beta\in\mathbb R^{n-k+1}_+$ and $\psi_\ell\equiv0$ for $\ell\ge2$. If $\psi$ has a symmetric monotone equilibrium whose bid distributions satisfy the MLRP, then (for every tie-breaking rule) the $k$-th-price auction has a symmetric monotone equilibrium, and the bid distributions $G^{kth}$ of every such equilibrium are more accurate than $G^\psi$.
--
--   Differences from the source:
--   - encoding: β ∈ ℝ^{n−k+1}_+ indexed by the ranks i = k, …, n → w : Fin n → ℝ nonnegative, nonzero, vanishing on the paper ranks < k; reason: the same vectors
--   - reading: “G^kth” (the kth-price bid distributions, whose equilibrium A.4 constructs) → existence of a kth-price equilibrium for every tie-breaking rule, and the accuracy claim for every such equilibrium; reason: the claim presupposes the kth-price equilibrium, which the proof constructs; its uniqueness is cited (Monderer–Tennenholtz 2000)
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: (G^ψ_θ) satisfies the MLRP (the MLRP is defined on p. 8 through densities) → FamilyMLRP: G_θ′ ≤_lr G_θ for all θ > θ′ in Θ, with densities w.r.t. a common dominating measure (Shaked–Shanthikumar 1.C); reason: bid distributions need not have Lebesgue densities; requiring one would exclude equilibria
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Appendix A.4 (proof of Proposition 2), p. 31

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- The generalized claim proved for Proposition 2 (arXiv:2609.21168v1, Appendix A.4, p. 31). Let
`1 ≤ k < n` and let `ψ` be the winner-pays auction with `ψ_1 = Σ_{i ≥ k} w_i b_(i)` for a nonzero
weight vector `w ∈ ℝ^{n-k+1}_+` (here indexed by all Lean ranks, vanishing on the paper's ranks
`< k`) and `ψ_ℓ ≡ 0` for `ℓ ≥ 2`. If `ψ` has a symmetric monotone equilibrium whose bids satisfy
the MLRP, then for every tie-breaking rule the `k`-th-price auction has a symmetric monotone
equilibrium, and every such equilibrium's bids are more accurate than `G^ψ`. -/
theorem claim_A_4 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k < n) (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hwk : ∀ i : Fin n, i.val + 1 < k → w i = 0)
    (hwne : w ≠ 0) (tb : TieBreak n) (β : ℝ → ℝ → ℝ)
    (hβ : IsSymMonoEq E n
      (fun ℓ b => if ℓ.val = 0 then ∑ i : Fin n, w i * orderStat b (i.val + 1) else 0) tb β)
    (hG : FamilyMLRP E.Θ (bidLaw E β)) :
    ∀ tbk : TieBreak n, (∃ βk : ℝ → ℝ → ℝ, IsSymMonoEq E n (kthPrice n k) tbk βk) ∧
      ∀ βk : ℝ → ℝ → ℝ, IsSymMonoEq E n (kthPrice n k) tbk βk →
        MoreAccurate E.Θ (bidLaw E βk) (bidLaw E β) := by sorry

end AuctionsExperiments
