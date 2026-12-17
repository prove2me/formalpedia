-- Prove2me | Theorems.hex_3b.hex_43.Thm_PrivPrivSPA_lemma_3_3
-- name    : PrivPrivSPA.lemma_3_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:41.22816+00:00
-- url     : https://prove2.me/theorems/3b4346c6-acce-5122-9352-2f6b8219519b
-- title:
--   Lemma 3.3 (corrected: truthful bidding is an equilibrium only if it obeys the bid restriction) — Winner-Dominance and No-Rent Winner give an efficient zero-surplus equilibrium
-- statement:
--   Let $I$ have real signals that are mutually independent with atomless marginals and lie in $[0,\bar v]$, and let Winner-Dominance and No-Rent Winner hold at almost every signal profile with a unique highest signal. Then, against truthful bidding $\sigma_j(s_j)=s_j$ by the others, no strategy in the model's class $\Sigma_i$ (p. 9) gives bidder $i$ more than bidding her signal; truthful bidding is efficient and the bidders' surplus is $0$; and whenever truthful bidding obeys the bid restriction of p. 9 (so that it belongs to $\Sigma_i$), it is a Bayes Nash equilibrium.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
--   - encoding: truthful bidding σ_i(s_i) = s_i → truthful N vbar: δ of the signal projected onto [0, vbar]; reason: equal to δ_{s_i} whenever s_i ∈ [0, v̄], which holds almost surely here; makes it a strategy into B after every real signal
--   - encoding: signal-profile marginal is a product of atomless marginal distributions → IsPrivatePrivate (independent signal coordinates) and NullSingletonClass of each signal marginal; reason: same condition
--   - reading: bidders bid their signals (σ_i(s_i) = s_i) → hypothesis: signals lie in [0, vbar] almost surely; reason: a bid lies in B = [0, v̄], so bidding one's signal presupposes signals in the bid space
--   - correction: conclusion: truthful bidding is an equilibrium (a member of Σ_i by p. 9, and a best reply within Σ_i), efficient, with zero surplus → best reply within Σ_i, efficiency and zero surplus unconditionally; the equilibrium conclusion (membership in Σ_i) under the premise that truthful bidding obeys the bid restriction; reason: the printed hypotheses do not imply membership: DISPROOF.md §1 gives a symmetric prior on V = {0, 0.29, 1} and independent atomless signals with Winner-Dominance and No-Rent Winner in which bidder 1 has value ≤ 0.29 after every signal in (0.30, 0.35), so truthful bidding is sure to exceed her value and is not in Σ_1; only the membership clause is made conditional
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Lemma 3.3, p. 14

import Mathlib
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Lemma 3.3, pp. 14–15.

Winner-Dominance and No-Rent Winner make truthful bidding an efficient zero-surplus
equilibrium (Lemma 3.3). Let the signals be real, mutually independent and atomless (the
signal-profile law is a product of atomless marginals), taking values in the bid space
`[0, v̄]`, and let Winner-Dominance and No-Rent Winner hold for almost every signal profile with a
unique highest signal. Then, when the other bidders bid their signals, no strategy of the model's
class `Σ_i` gives bidder `i` more than bidding her signal; truthful bidding is efficient and the
bidders' surplus is `0`; and whenever truthful bidding itself obeys the p. 9 bid restriction (so
that it belongs to `Σ_i`), truthful bidding is a Bayes Nash equilibrium.

**Formalization Note.** Signals in `[0, v̄]` a.s. is implicit in "bidding their signals" (a bid
lies in `B = [0, v̄]`). Correction: the printed claim that truthful bidding *is* an equilibrium
includes its membership in `Σ_i`, which the printed hypotheses do not imply (counterexample in
`DISPROOF.md` §1: a symmetric prior with `V = {0, 0.29, 1}` and independent atomless signals in
which bidder 1's value is `≤ 0.29` after every signal in `(0.3, 0.35)`). Only that membership is
made conditional; the best-reply property, efficiency and zero surplus are stated
unconditionally. -/
theorem lemma_3_3 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (I : RealInfo P)
    (hPP : I.IsPrivatePrivate) (hatom : ∀ i, NullSingletonClass (I.sigMarg i))
    (hbid : ∀ i, ∀ᵐ t ∂(I.sigMarg i), t ∈ Set.Icc 0 P.vbar)
    (hWD : WinnerDominanceUniqueTop I) (hNRW : NoRentWinnerUniqueTop I) :
    (∀ i (τ : MixedStrategy ℝ), I.Admissible i τ →
      I.bidderSurplus (Function.update (truthful N P.vbar) i τ) i ≤
        I.bidderSurplus (truthful N P.vbar) i) ∧
    ((∀ i, I.BidRestricted i (truthful N P.vbar i)) → I.IsBNE (truthful N P.vbar)) ∧
    I.IsEfficient (truthful N P.vbar) ∧ I.surplus (truthful N P.vbar) = 0 := by sorry

end PrivPrivSPA
