-- Prove2me | Theorems.hex_28.hex_88.Thm_FoundationsML_ModelSelection_srm_prior_weighted_expected_one_plus_eps
-- name    : FoundationsML.ModelSelection.srm_prior_weighted_expected_one_plus_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:15:20.055451+00:00
-- url     : https://prove2.me/theorems/28888cc6-9db6-59f6-93f0-2bbea01b9359
-- title:
--   Prior-weighted SRM in expectation, constant $1+\varepsilon$: $\mathbb E[R(h_{\hat\imath})]\le(1+\varepsilon)R(h_i)+\frac{(1+\varepsilon)^2}{2\varepsilon m}\log\frac1{w_i}$
-- statement:
--   An in-expectation oracle inequality for structural risk minimization with a prior over a countable family of hypotheses. Its multiplicative constant $1+\varepsilon$ can be made arbitrarily close to $1$, and there is no additive confidence term.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $h_0,h_1,\dots$ hypotheses with measurable disagreement sets. Let $w_i\ge0$ be summable weights with $\sum_iw_i\le1$. Fix $\varepsilon>0$ and, for samples $S\sim D^m$ with $m\ge1$, let $\hat\imath(S)$ be a measurable penalized empirical risk minimizer: $w_{\hat\imath}>0$ and
--   $$\widehat R_S(h_{\hat\imath})+\frac{1+\varepsilon}{2\varepsilon m}\log\frac1{w_{\hat\imath}}\le\widehat R_S(h_i)+\frac{1+\varepsilon}{2\varepsilon m}\log\frac1{w_i}\quad\text{for all }i\text{ with }w_i>0 .$$
--   Then for every $i$ with $w_i>0$,
--   $$\mathbb E_S\big[R(h_{\hat\imath(S)})\big]\le(1+\varepsilon)\,R(h_i)+\frac{(1+\varepsilon)^2}{2\varepsilon m}\log\frac1{w_i}.$$
--
--   For $\varepsilon=1$ this is $\mathbb E[R(h_{\hat\imath})]\le2R(h_i)+\frac2m\log\frac1{w_i}$ (`srm_prior_weighted_expected_fast_rate`). Choosing $\varepsilon$ to balance the two terms gives $\mathbb E[R(h_{\hat\imath})]\le R(h_i)+O\big(\sqrt{R(h_i)\log(1/w_i)/m}+\log(1/w_i)/m\big)$ for a single fixed comparator. This is an expectation counterpart of the SRM learning guarantee (Theorem 4.2), with an arbitrary prior in place of the $1/k^2$ weights.
--
--   **Formalization Note.** Measurability of the selection rule (a map into $\mathbb N$) is assumed so that $S\mapsto R(h_{\hat\imath(S)})$ is a random variable.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and the weighted union bound in the proof of Theorem 4.2, pp. 65-67; exponential-moment (Chernoff) bounds of Appendix D and Jensen's inequality

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected oracle inequality with constant `1 + ε` for SRM over a countable family with prior
weights `w` (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Section 4.3, SRM objective (4.4) and the weighted union bound of Theorem 4.2, pp. 65-67): for every
`ε > 0`, if `sel` measurably minimizes `R̂_S(h_i) + (1+ε) log(1/w_i)/(2ε m)`, then
`E[R(h_sel)] ≤ (1+ε) R(h_i) + (1+ε)² log(1/w_i)/(2ε m)` for every `i` with `w_i > 0`. -/
theorem srm_prior_weighted_expected_one_plus_eps {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ i, MeasurableSet {x | h i x ≠ c x})
    (w : ℕ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hws : Summable w) (hw1 : ∑' i, w i ≤ 1)
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε)
    (sel : (Fin m → X) → ℕ) (hsel_meas : Measurable sel) (hsel0 : ∀ S, 0 < w (sel S))
    (hopt : ∀ S i, 0 < w i →
      EmpiricalError S c (h (sel S)) + (1 + ε) * Real.log (1 / w (sel S)) / (2 * ε * m) ≤
        EmpiricalError S c (h i) + (1 + ε) * Real.log (1 / w i) / (2 * ε * m))
    (i : ℕ) (hi : 0 < w i) :
    ∫ S, GeneralizationError D c (h (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      (1 + ε) * GeneralizationError D c (h i) +
        (1 + ε) ^ 2 * Real.log (1 / w i) / (2 * ε * m) := by sorry

end FoundationsML.ModelSelection
