-- Prove2me | Theorems.hex_27.hex_68.Thm_FoundationsML_ModelSelection_holdout_error_bernstein_upper_bound
-- name    : FoundationsML.ModelSelection.holdout_error_bernstein_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:52:34.516084+00:00
-- url     : https://prove2.me/theorems/276877ac-400d-45e5-942c-1b80a9233e58
-- title:
--   Bernstein-type bound: w.p. $\ge1-\delta$, $\widehat R_S(h)\le R(h)+\sqrt{2R(h)\log(1/\delta)/m}+\log(1/\delta)/m$
-- statement:
--   A variance-sensitive high-probability bound showing that the empirical error of a fixed hypothesis rarely exceeds its true error by much.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S(h)$ be the empirical (hold-out) error on $S$. Then for every $\delta\in(0,1]$, with probability at least $1-\delta$,
--   $$\widehat R_S(h)\le R(h)+\sqrt{\frac{2\,R(h)\log(1/\delta)}{m}}+\frac{\log(1/\delta)}{m}.$$
--
--   This is the Bernstein form of the multiplicative Chernoff upper tail `holdout_error_multiplicative_chernoff_upper`, using $\mathbb P[\widehat R_S(h)\ge R(h)+\varepsilon]\le\exp\big(-m\varepsilon^2/(2R(h)+\varepsilon)\big)$. The deviation term scales with $\sqrt{R(h)/m}$ and becomes $\log(1/\delta)/m$ when $R(h)=0$. It complements the lower-side bound `holdout_error_relative_deviation_bound`.
--
--   **Formalization Note.** No measurability of the event is required; the probability is Lean's outer measure of the success event.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (multiplicative Chernoff bounds, upper tail, Bernstein delta-form); applied to the validation error of Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Bernstein-type high-probability upper bound on the hold-out (empirical) error of a fixed
hypothesis, from the multiplicative Chernoff upper tail (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Appendix D; Section 4.5): with probability at
least `1 − δ`, `R̂_S(h) ≤ R(h) + √(2 R(h) log(1/δ) / m) + log(1/δ) / m`. -/
theorem holdout_error_bernstein_upper_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h ≤ GeneralizationError D c h +
          Real.sqrt (2 * GeneralizationError D c h * Real.log (1 / δ) / m) +
          Real.log (1 / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
