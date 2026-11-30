-- Prove2me | Theorems.hex_3c.hex_27.Thm_FoundationsML_ModelSelection_srm_prior_weighted_expected_fast_rate
-- name    : FoundationsML.ModelSelection.srm_prior_weighted_expected_fast_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:40:27.955133+00:00
-- url     : https://prove2.me/theorems/3c2762f9-95e7-5d48-b3d6-1e37e68ab6c9
-- title:
--   Prior-weighted SRM in expectation: $\mathbb E[R(h_{\hat\imath})]\le2R(h_i)+\frac2m\log\frac1{w_i}$
-- statement:
--   An in-expectation oracle inequality for structural risk minimization with a prior over a countable family of hypotheses, with logarithmic penalties and no additive confidence term.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $h_0,h_1,\dots$ a countable family of hypotheses with measurable disagreement sets. Let $w_i\ge0$ be summable weights with $\sum_iw_i\le1$. For samples $S\sim D^m$, $m\ge1$, let $\hat\imath(S)$ be a measurable penalized empirical risk minimizer: $w_{\hat\imath(S)}>0$ and
--   $$\widehat R_S(h_{\hat\imath})+\frac1m\log\frac1{w_{\hat\imath}}\le\widehat R_S(h_i)+\frac1m\log\frac1{w_i}\quad\text{for all }i\text{ with }w_i>0 .$$
--   Then for every $i$ with $w_i>0$,
--   $$\mathbb E_S\big[R(h_{\hat\imath(S)})\big]\le2\,R(h_i)+\frac2m\log\frac1{w_i}.$$
--
--   This is the expectation counterpart of the SRM learning guarantee (Theorem 4.2), with the $1/k^2$ weights of its union bound replaced by an arbitrary prior. For $K$ candidates with uniform weights $w_i=1/K$, it reduces to $\mathbb E[R(h_{\hat\imath})]\le2\min_iR(h_i)+\frac{2\log K}m$ for validation-based selection. The penalty enters at the fast rate $\log(1/w_i)/m$, at the price of the factor $2$.
--
--   **Formalization Note.** Measurability of the selection rule $\hat\imath$ (a map into $\mathbb N$) is assumed so that $S\mapsto R(h_{\hat\imath(S)})$ is a bona fide random variable.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and the weighted union bound in the proof of Theorem 4.2, pp. 65-67; exponential-moment (Chernoff) bounds of Appendix D and Jensen's inequality

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected fast-rate guarantee for SRM over a countable family with prior weights `w`
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.3,
SRM objective (4.4) and the weighted union bound of Theorem 4.2, pp. 65-67): if `sel` measurably
minimizes `R̂_S(h_i) + log(1/w_i)/m`, then `E[R(h_sel)] ≤ 2 R(h_i) + 2 log(1/w_i)/m` for every `i`
with `w_i > 0`. -/
theorem srm_prior_weighted_expected_fast_rate {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ i, MeasurableSet {x | h i x ≠ c x})
    (w : ℕ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hws : Summable w) (hw1 : ∑' i, w i ≤ 1)
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → ℕ) (hsel_meas : Measurable sel)
    (hsel0 : ∀ S, 0 < w (sel S))
    (hopt : ∀ S i, 0 < w i →
      EmpiricalError S c (h (sel S)) + Real.log (1 / w (sel S)) / m ≤
        EmpiricalError S c (h i) + Real.log (1 / w i) / m)
    (i : ℕ) (hi : 0 < w i) :
    ∫ S, GeneralizationError D c (h (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      2 * GeneralizationError D c (h i) + 2 * Real.log (1 / w i) / m := by sorry

end FoundationsML.ModelSelection
