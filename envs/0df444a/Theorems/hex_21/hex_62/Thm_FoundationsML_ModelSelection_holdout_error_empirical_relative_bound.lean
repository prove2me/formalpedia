-- Prove2me | Theorems.hex_21.hex_62.Thm_FoundationsML_ModelSelection_holdout_error_empirical_relative_bound
-- name    : FoundationsML.ModelSelection.holdout_error_empirical_relative_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:56:42.653559+00:00
-- url     : https://prove2.me/theorems/21623c5e-2240-5c99-b684-94a11a2aa9b4
-- title:
--   Empirical relative bound: w.p. $\ge1-\delta$, $R(h)\le\widehat R_S(h)+\sqrt{2\widehat R_S(h)\log(1/\delta)/m}+2\log(1/\delta)/m$
-- statement:
--   A computable high-probability upper bound on the true error of a fixed hypothesis, which is fast when the empirical error is small.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S(h)$ be the empirical (hold-out) error on $S$. Then for every $\delta\in(0,1]$, with probability at least $1-\delta$,
--   $$R(h)\le\widehat R_S(h)+\sqrt{\frac{2\,\widehat R_S(h)\log(1/\delta)}{m}}+\frac{2\log(1/\delta)}{m}.$$
--
--   Every quantity on the right-hand side is observable. When $\widehat R_S(h)=0$, the bound gives $R(h)\le2\log(1/\delta)/m$: the fast $1/m$ rate of the consistent case, recovered here for a single validated hypothesis. In general the deviation is $O\big(\sqrt{\widehat R_S(h)/m}+1/m\big)$. This refines the Hoeffding-based guarantee $\sqrt{\log(1/\delta)/(2m)}$ used to evaluate a selected hypothesis on a hold-out sample.
--
--   **Formalization Note.** No measurability of the event is required; the probability is Lean's outer measure of the success event.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (multiplicative Chernoff bounds, lower tail, empirical delta-form); applied to the validation error of Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Fully empirical relative-deviation bound for the hold-out error of a fixed hypothesis
(multiplicative Chernoff, Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, Appendix D; Section 4.5): with probability at least `1 − δ`,
`R(h) ≤ R̂_S(h) + √(2 R̂_S(h) log(1/δ) / m) + 2 log(1/δ) / m`. -/
theorem holdout_error_empirical_relative_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | GeneralizationError D c h ≤ EmpiricalError S c h +
          Real.sqrt (2 * EmpiricalError S c h * Real.log (1 / δ) / m) +
          2 * Real.log (1 / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
