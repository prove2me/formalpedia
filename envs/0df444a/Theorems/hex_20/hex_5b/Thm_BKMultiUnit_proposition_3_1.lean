-- Prove2me | Theorems.hex_20.hex_5b.Thm_BKMultiUnit_proposition_3_1
-- name    : BKMultiUnit.proposition_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:27:54.451656+00:00
-- url     : https://prove2.me/theorems/205b5acb-11a2-5654-8db5-0e44a4489190
-- title:
--   Proposition 3.1 — CC(n, F_MHR) = CC(n, F_TEXP) in the balanced market (corrected: atom-tolerant MHR class)
-- statement:
--   **Proposition 3.1 (Characterization of a subclass of worst-case MHR distributions).** In the $n$-unit, $n$-buyer balanced market, the competition complexity of the VCG Auction over the MHR distributions equals that over the truncated exponential distributions:
--   $$\mathrm{CC}(n,\mathcal F_{MHR})=\mathrm{CC}(n,\mathcal F_{TEXP}),$$
--   where $\mathrm{CC}(n,\mathcal F)=\mathrm{CC}(n,n,\mathcal F,1)$, an element of $\mathbb N\cup\{\infty\}$.
--
--   Differences from the source:
--   - correction: λ-regular / MHR distributions are defined for distributions with a density f (PDF p. 8: "We assume that F has a probability density function"), via λ·v − (1−F(v))/f(v) non-decreasing (p. 9) → lambdaRegClass λ: probability measures on [0,∞) with v ↦ S(v)^{−λ} (resp. −log S(v) at λ = 0) convex on {v ≥ 0 : S(v) > 0}, S(v) = Pr[x ≥ v] (published SinglePointPricing.Det.IsAlphaSR (1−λ)), plus a monopoly price in the support; no density required, so an atom at the top of the support is allowed; reason: the paper's own worst-case distributions F_(0,r), F_(λ,r) (Definitions 3.1, 4.1) have an atom of mass 1/r at r and are asserted to lie in F_MHR / F_(λ-Reg) (PDF pp. 12, 15); with the density requirement F_TEXP ⊄ F_MHR and the worst-case reduction compares against a class that does not contain its own extremal distributions. For distributions with a density the two conditions coincide ((S^{−λ})'' = λS^{−λ}(h' + λh²), h = f/S); the class only adds distributions with a top atom. Excluded cases: none of the paper's distributions
--   - reading: the n-unit, n-buyer market (n ∈ ℕ) → every n ∈ ℕ, including n = 0 (both sides 0); reason: the paper does not say whether ℕ contains 0; the n = 0 instance is degenerate and true
--   - encoding: RevOPT_{m:n}(F): revenue of the Bayesian-Optimal Mechanism with a (unspecified) monopoly reserve r* (Lemma 2.1) → revOPT m n μ = supremum over all monopoly reserves r of the mechanism's revenue revOPTWith m n μ r; reason: for the paper's distributions every monopoly reserve gives the same optimal revenue, so the supremum is that common value
--   - encoding: CC = min{k ∈ ℕ : …}, ∞ if no k works; revenues are expectations → compComplexity / ccSL in ℕ∞ (infimum over k ∈ ℕ, ⊤ when empty); revenues are ℝ≥0∞ lower integrals over the product law μ^N, Γ enters as ENNReal.ofReal Γ; reason: Lean convention for the paper's min-or-∞ and for non-negative expectations; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Proposition 3.1, p. 12

import Mathlib
import Definitions.hex_ba.hex_65.Def_BKMultiUnit_compComplexity
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
import Definitions.hex_05.hex_5c.Def_BKMultiUnit_texpClass

open MeasureTheory

namespace BKMultiUnit

/-- **Proposition 3.1** (Characterization of a subclass of worst-case MHR distributions; Babaioff,
Feng and Luo, arXiv:2602.11959v1, Proposition 3.1, p. 12 (PDF p. 12)). The competition complexity of
the VCG Auction in the `n`-unit, `n`-buyer balanced market over the MHR distributions coincides with
that over the truncated exponential distributions: `CC(n, F_MHR) = CC(n, F_TEXP)`.

Formalization Note. `CC(n, 𝓕) = compComplexity n n 𝓕 1` in `ℕ∞`; `F_MHR = lambdaRegClass 0`;
`F_TEXP = texpClass`. Stated for every `n ∈ ℕ` (at `n = 0` both sides are `0`). -/
theorem proposition_3_1 (n : ℕ) :
    compComplexity n n (lambdaRegClass 0) 1 = compComplexity n n texpClass 1 := by sorry

end BKMultiUnit
