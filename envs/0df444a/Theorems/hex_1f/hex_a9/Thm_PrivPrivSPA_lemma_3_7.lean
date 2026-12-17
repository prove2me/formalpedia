-- Prove2me | Theorems.hex_1f.hex_a9.Thm_PrivPrivSPA_lemma_3_7
-- name    : PrivPrivSPA.lemma_3_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:38.133916+00:00
-- url     : https://prove2.me/theorems/1fa98af6-82b5-55cd-bd76-305026eddda9
-- title:
--   Lemma 3.7 (corrected: strict modulo null deviations; truthful bidding is an equilibrium only if it obeys the bid restriction) — truthful bidding is a strict equilibrium with 0 < BS ≤ ε
-- statement:
--   Let $0<\varepsilon\le1$ and let $I$ be a symmetric private private information structure with common signal space $(a,b)\subseteq[0,\bar v]$, $0<b-a\le\varepsilon$, whose interim values satisfy, at almost every profile $s$ with a unique highest signal held by $i$: (2a) $x_i(s)=\mathrm{secmax}(s)-\frac{(\mathrm{secmax}(s)-a)\varepsilon}{2N}$ if $a<\mathrm{secmax}(s)<\frac{s_i+a}2$ and $x_i(s)=\mathrm{secmax}(s)+\frac{(s_i-\mathrm{secmax}(s))\varepsilon}N$ if $\frac{s_i+a}2\le\mathrm{secmax}(s)<b$; (2b) $x_k(s)\le x_i(s)$ for every $k\ne i$. Then, against truthful bidding by the others, every strategy in the model's class $\Sigma_i$ that differs from bidding one's signal on a set of signals of positive probability gives bidder $i$ strictly less; $0<\mathrm{BS}(I,\sigma)\le\varepsilon$; and whenever truthful bidding obeys the bid restriction of p. 9 (so that it belongs to $\Sigma_i$), it is a strict equilibrium.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
--   - encoding: truthful bidding σ_i(s_i) = s_i → truthful N vbar: δ of the signal projected onto [0, vbar]; reason: equal to δ_{s_i} whenever s_i ∈ [0, v̄], which holds almost surely here; makes it a strategy into B after every real signal
--   - correction: strict equilibrium: all inequalities of Definition 2.1 strict → strict inequality for every admissible deviation that differs from σ_i on a set of signals of positive probability (IsStrictBNE); reason: literally unsatisfiable (σ†_i = σ_i or a null-set change gives equality); footnote 10 ("unique best response") and the proof of Lemma 3.7 (pp. 45–48, every bid b ≠ s_i strictly worse) support the repair
--   - reading: "Fix an arbitrarily small ε > 0" → 0 < ε ≤ 1; reason: the proof uses ε ∈ (0, 1] ("for N ≥ 2 and ε ∈ (0,1]", p. 47)
--   - reading: common signal space with uniform marginals (Definition 3.1) → real signals, uniform on a common interval (a, b) with 0 ≤ a < b ≤ vbar (IsSymPP); reason: Section 3.2 (p. 16) fixes the signal space S̄ = (s̲, s̄), s̲, s̄ ∈ [0, max V]; "uniform" needs such a reference set
--   - reading: posterior conditions for every signal profile s → for almost every signal profile (with respect to the signal law), via the conditional kernel postOf; reason: posteriors (regular conditional laws) are defined only up to null sets of signal profiles
--   - correction: conclusion: truthful bidding is a strict equilibrium (a member of Σ_i by p. 9, strictly better than every other strategy in Σ_i) → strict optimality within Σ_i and 0 < BS ≤ ε unconditionally; the strict-equilibrium conclusion (membership in Σ_i) under the premise that truthful bidding obeys the bid restriction; reason: for a countably infinite value space the printed hypotheses do not imply membership: DISPROOF.md §6 gives a symmetric private private structure meeting conditions 1-2 with values on the rationals of [0,1] in which the winner's value is always strictly below her own signal and the losers' values are 0, so truthful bidding is sure to exceed the value after every signal; only the membership clause is made conditional
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Lemma 3.7, p. 19

import Mathlib
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Lemma 3.7, p. 19.

Truthful bidding is a strict equilibrium with small positive surplus (Lemma 3.7). Let
`0 < ε ≤ 1` and let `I` be a symmetric private private structure with common signal space
`(a, b) ⊆ [0, v̄]`, `0 < b − a ≤ ε`, whose interim values satisfy (2a) for the unique top bidder
and (2b) for every other bidder at almost every profile with a unique highest signal. Then, when
the other bidders bid their signals, every strategy of the model's class `Σ_i` that differs from
bidding one's signal on a positive-probability set of signals gives bidder `i` strictly less;
`0 < BS(I,σ) ≤ ε`; and whenever truthful bidding itself obeys the p. 9 bid restriction (so that it
belongs to `Σ_i`), truthful bidding is a strict equilibrium.

**Formalization Note.** "Fix an arbitrarily small `ε > 0`" is read as `ε ∈ (0, 1]`, the range
the proof uses ("for `N ≥ 2` and `ε ∈ (0,1]`", p. 47). Strictness is `IsStrictBNE`
(deviations differing on a positive-probability set of signals). `(a, b) ⊆ [0, v̄]` is
Section 3.2's interval (p. 16) and makes truthful bidding a strategy into `B`. Correction: the
printed claim that truthful bidding *is* a strict equilibrium includes its membership in `Σ_i`,
which the printed hypotheses do not imply when the value space is countably infinite
(counterexample in `DISPROOF.md` §6: values on the rationals of `[0, 1]`, the winner's value
always strictly below her signal, the losers' values `0`). Only that membership is made
conditional; strict optimality against `Σ_i` deviations and `0 < BS ≤ ε` are unconditional. -/
theorem lemma_3_7 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (I : RealInfo P) (a b : ℝ) (hI : Lemma37Conditions I a b ε) :
    (∀ i (τ : MixedStrategy ℝ), I.Admissible i τ →
      ¬ (∀ᵐ t ∂(I.sigMarg i), τ.κ t = (truthful N P.vbar i).κ t) →
      I.bidderSurplus (Function.update (truthful N P.vbar) i τ) i <
        I.bidderSurplus (truthful N P.vbar) i) ∧
    ((∀ i, I.BidRestricted i (truthful N P.vbar i)) → I.IsStrictBNE (truthful N P.vbar)) ∧
    0 < I.surplus (truthful N P.vbar) ∧ I.surplus (truthful N P.vbar) ≤ ε := by sorry

end PrivPrivSPA
