-- Prove2me | Theorems.hex_3e.hex_0d.Thm_PrivPrivSPA_theorem_5_2
-- name    : PrivPrivSPA.theorem_5_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:14:05.290582+00:00
-- url     : https://prove2.me/theorems/3e0d0a3b-156d-5c4f-a86e-ebd2982e1ef1
-- title:
--   Theorem 5.2 — the IPV efficient frontier between full extraction and full revelation
-- statement:
--   If $\lambda$ is a product measure (IPV), then for every $(B,R)\in\mathbb R_+^2$ with $B+R=\overline{\mathrm{WEL}}$ and $B\le\mathrm{BS}^F=\mathbb E_\lambda[\max(v)-\mathrm{secmax}(v)]$ there are a private private information structure and an equilibrium $\sigma$ with $\mathrm{Rev}(I,\sigma)=R$ and $\mathrm{BS}(I,\sigma)=B$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
--   - encoding: the prior λ is a product measure → P.law = Measure.pi of its one-dimensional marginals; reason: same condition
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Theorem 5.2, p. 23

import Mathlib
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Theorem 5.2, p. 23.

The IPV efficient frontier between full extraction and full revelation (Theorem 5.2).
If the prior is a product measure, then for every `(B, R) ≥ 0` with `B + R = WEL̄` and
`B ≤ BS^F = E_λ[max(v) − secmax(v)]` there are a private private structure and an equilibrium
with `Rev(I,σ) = R` and `BS(I,σ) = B`.

**Formalization Note.** The IPV setting is `P.IsIPV` (the prior equals the product of its
marginals; with exchangeability the values are i.i.d.). The statement is exact, as printed. -/
theorem theorem_5_2 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hIPV : P.IsIPV) (B R : ℝ)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hsum : B + R = P.welMax) (hBle : B ≤ P.bsFull) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsPrivatePrivate ∧ I.IsBNE σ ∧ I.revenue σ = R ∧ I.surplus σ = B := by sorry

end PrivPrivSPA
