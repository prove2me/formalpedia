-- Prove2me | Theorems.hex_04.hex_ed.Thm_FoundationsML_ModelSelection_holdout_error_relative_deviation_bound
-- name    : FoundationsML.ModelSelection.holdout_error_relative_deviation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:49:32.439417+00:00
-- url     : https://prove2.me/theorems/04ed8739-0be6-5d02-a85b-17d8e0f56ed4
-- title:
--   Relative deviation bound for the hold-out error: w.p. $\ge1-\delta$, $R(h)\le\widehat R_S(h)+\sqrt{2R(h)\log(1/\delta)/m}$
-- statement:
--   A high-probability bound on the true error of a fixed hypothesis whose deviation term scales with $\sqrt{R(h)}$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S(h)$ be the empirical error on $S$. Then for every $\delta\in(0,1]$, with probability at least $1-\delta$,
--   $$R(h)\le\widehat R_S(h)+\sqrt{\frac{2\,R(h)\log(1/\delta)}{m}} .$$
--
--   This is the $\delta$-form of the multiplicative Chernoff lower tail `holdout_error_multiplicative_chernoff_lower`. Solving the quadratic inequality in $\sqrt{R(h)}$ gives $R(h)\le\widehat R_S(h)+\sqrt{2\widehat R_S(h)\log(1/\delta)/m}+2\log(1/\delta)/m$. So for a hypothesis with small validation error, the price of estimation is of order $\log(1/\delta)/m$ instead of the $\sqrt{\log(1/\delta)/m}$ given by Hoeffding's inequality.
--
--   **Formalization Note.** No measurability of the event is required; the probability is Lean's outer measure of the success event.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (multiplicative Chernoff bounds, lower tail, delta-form); applied to the validation error of Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Relative-deviation (variance-sensitive) high-probability bound for the hold-out error of a
fixed hypothesis, from the multiplicative Chernoff lower tail (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Appendix D; Section 4.5): with probability at
least `1 − δ`, `R(h) ≤ R̂_S(h) + √(2 R(h) log(1/δ) / m)`. -/
theorem holdout_error_relative_deviation_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | GeneralizationError D c h ≤ EmpiricalError S c h +
          Real.sqrt (2 * GeneralizationError D c h * Real.log (1 / δ) / m)}).toReal := by sorry

end FoundationsML.ModelSelection
