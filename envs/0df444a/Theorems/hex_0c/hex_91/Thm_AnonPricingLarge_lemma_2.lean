-- Prove2me | Theorems.hex_0c.hex_91.Thm_AnonPricingLarge_lemma_2
-- name    : AnonPricingLarge.lemma_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:26.916746+00:00
-- url     : https://prove2.me/theorems/0c91eb86-5e0e-55f6-9e2f-1a87cdf02516
-- title:
--   Lemma 2 — reduction to constant-negative-virtual-value distributions with a weakly larger ratio (corrected: the virtual value is constant below the monopoly price, as the proof's construction gives)
-- statement:
--   **Lemma 2.** Let $k\ge1$ and $\varepsilon\in(0,1]$. For every $\varepsilon$-large instance $F$ of quasi-regular value distributions with $0<\mathrm{AP}_k(F)$ and $\mathrm{OPT}_k(F)<\infty$ there is an instance $\widehat F$ of constant-negative-virtual-value distributions that is $\varepsilon$-large (same $\varepsilon$), has $0<\mathrm{AP}_k(\widehat F)$, $\mathrm{OPT}_k(\widehat F)<\infty$, and
--   $$\frac{\mathrm{OPT}_k(F)}{\mathrm{AP}_k(F)}\ \le\ \frac{\mathrm{OPT}_k(\widehat F)}{\mathrm{AP}_k(\widehat F)}.$$
--
--   Differences from the source:
--   - correction: constant negative virtual value distribution: ∃ z < 0, φ(v) ≤ 0 ⇒ φ(v) = z (density-based φ) → IsConstNegVV: Pr[v ≥ p] = 1/(1 + b·p) for p ∈ [0, v*] with v* a monopoly price (or for all p ≥ 0 when the monopoly revenue is not attained), b ≥ 0; reason: the printed definition and the proof of Lemma 2 (p. 8) disagree: the proof takes q* to be 'the monopoly quantile, i.e., the smallest quantile with non-positive virtual value' and builds F̂ with R̂ = R on [0, q*) and R̂ affine on [q*, 1]; for a quasi-regular revenue curve that dips before its maximum these two quantiles differ, and the F̂ the proof builds keeps the dip, i.e. has negative virtual values other than z above the monopoly price, so it is not a constant negative virtual value distribution in the printed sense; IsConstNegVV is the property the construction delivers (with a density, φ ≡ −1/b below the monopoly price), and only this property is used downstream (the proof of Proposition 2 decomposes the curve up to q*); excluded cases: none on the hypothesis side; the conclusion's class constrains the law below the monopoly price only
--   - reading: 'satisfies the large market assumption' for F and for F̂ → both are ε-large for the same ε ∈ (0, 1]; reason: the proof keeps every monopoly revenue and OPT, so the same ε is meant
--   - encoding: the ratio OPT(F)/AP(F) over every instance → only instances with 0 < AP(F) and OPT(F) < ∞ enter the ratio; reason: nondegeneracy: the ratio is undefined when AP(F) = 0 (all values 0) and is ∞/∞ when OPT(F) = ∞
--   - reading: Definition 2: φ^CE(v) = E[φ(v̂) | v̂ ≤ v] weakly increasing, φ(v) = v − (1 − F(v))/f(v) (needs a density) → published QuerySampleRev.Supplement.IsQuasiRegular: p ↦ (Pr[v ≥ p]⁻¹ − 1)/p non-decreasing on p > 0 (+∞ where Pr[v ≥ p] = 0); reason: for a law with a density φ^CE(v) = −v(1 − F(v))/F(v), so the two conditions coincide; the density-free form also covers the paper's triangular laws, which have an atom and which the paper treats as (quasi-)regular (p. 8)
--   - encoding: monopoly revenue R_i(q*_i) = max_q q·v_i(q) (Definition 3) → QuerySampleRev.rStar (F_i) = sup_{p ≥ 0} p·Pr[v_i ≥ p]; reason: the maximum of the revenue curve equals the supremum of price revenues for a value law; the supremum also gives r* for Tri with q* = 0, whose maximum is not attained (footnote 2)
--   - encoding: max_F OPT(F)/AP(F), AP(F) = max_p AP(p,F), OPT(F) = max over IC, IR mechanisms → suprema in [0, ∞] (ℝ≥0∞); the ratio is the ℝ≥0∞ quotient; reason: Lean convention for a maximum that need not be attained; same value whenever the maximum exists
--   - encoding: n agents with independent values v_i ∈ ℝ_+, v_i ∼ F_i; revelation mechanisms x : ℝ^n → [0,1]^n, Σ_i x_i ≤ k, p : ℝ^n → ℝ^n with interim IC and IR for any values v_i, v'_i → agents Fin n; F_i : ProbabilityMeasure ℝ with no mass on (−∞, 0); measurable mechanisms with integrable payments; IC and IR for all values v_i, v'_i ≥ 0, interim expectations as integrals over the product prior; reason: Lean conventions under which the paper's expectations exist; values are in ℝ_+ by the model (p. 4)
--   - reading: take-it-or-leave-it offers at price p (p. 5); acceptance at a tie not specified → an agent buys iff v_i ≥ price; reason: matches the quantile convention q(v) = Pr[z ≥ v] (p. 5) and makes a triangular atom sell at its monopoly price; AP(F) and SPP(F) are suprema and are unaffected
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Lemma 2, p. 8

import Mathlib
import Definitions.hex_c2.hex_de.Def_QuerySampleRev_Supplement_IsQuasiRegular
import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
import Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP
import Definitions.hex_3a.hex_bb.Def_AnonPricingLarge_IsEpsLarge
import Definitions.hex_21.hex_8c.Def_AnonPricingLarge_IsConstNegVV

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Lemma 2 (reduction to constant negative virtual values).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Lemma 2, p. 8: "For any
instance `F` with quasi-regular distributions that satisfies the large market assumption, there exists another
instance `F̂` with constant negative virtual value distributions that also satisfies the large market assumption
and a weakly larger approximation ratio."

For `k ≥ 1` and `ε ∈ (0, 1]`, every `ε`-large instance `F` of quasi-regular value distributions with `0 < AP_k(F)` and
`OPT_k(F) < ∞` has a companion instance `F̂` of value distributions that are constant-negative-virtual-value
distributions, which is `ε`-large for the same `ε`, has `0 < AP_k(F̂)`, `OPT_k(F̂) < ∞`, and
`OPT_k(F)/AP_k(F) ≤ OPT_k(F̂)/AP_k(F̂)`.

**Formalization Note.** "The large market assumption" is `ε`-largeness with the same `ε` on both sides. The
nondegeneracy of `F̂` (`0 < AP`, `OPT < ∞`) is asserted so that the ratio comparison is between genuine ratios. The
constant-negative-virtual-value property is the density-free `IsConstNegVV`. -/
theorem lemma_2 (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ)
    (hval : ∀ i, IsValueLaw (F i : Measure ℝ))
    (hqr : ∀ i, QuerySampleRev.Supplement.IsQuasiRegular (F i : Measure ℝ))
    (hlarge : IsEpsLarge k ε F) (hAP : 0 < AP k F) (hOPT : OPT k F < ⊤) :
    ∃ (m : ℕ) (G : Fin m → ProbabilityMeasure ℝ),
      (∀ i, IsValueLaw (G i : Measure ℝ)) ∧ (∀ i, IsConstNegVV (G i : Measure ℝ)) ∧
      IsEpsLarge k ε G ∧ 0 < AP k G ∧ OPT k G < ⊤ ∧
      OPT k F / AP k F ≤ OPT k G / AP k G := by sorry

end AnonPricingLarge
