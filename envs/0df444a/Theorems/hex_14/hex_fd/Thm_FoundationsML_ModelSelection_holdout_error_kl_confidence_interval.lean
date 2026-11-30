-- Prove2me | Theorems.hex_14.hex_fd.Thm_FoundationsML_ModelSelection_holdout_error_kl_confidence_interval
-- name    : FoundationsML.ModelSelection.holdout_error_kl_confidence_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:17:44.053301+00:00
-- url     : https://prove2.me/theorems/14fd3515-f22c-5bb4-ac01-89e4bcf92f50
-- title:
--   Relative-entropy confidence interval: w.p. $\ge1-\delta$, $\mathrm{kl}(\widehat R_S(h)\|R(h))\le\log(2/\delta)/m$
-- statement:
--   With high probability the hold-out error and the true error of a fixed hypothesis are close in relative entropy.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R=R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$, assumed to satisfy $0<R<1$. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S=\widehat R_S(h)$ be the empirical error on $S$. Then for every $\delta>0$, with probability at least $1-\delta$,
--   $$\mathrm{kl}\big(\widehat R_S\,\big\|\,R\big)\le\frac{\log(2/\delta)}{m},\qquad\mathrm{kl}(q\,\|\,R)=q\log\frac qR+(1-q)\log\frac{1-q}{1-R}.$$
--
--   Since $\mathrm{kl}(\widehat R_S\|\cdot)$ is convex with minimum $0$ at $\widehat R_S$, the set of $R$ satisfying this inequality is an interval around the observed error. It is the confidence interval for a classifier's error from held-out data, as used to evaluate the selected model in the cross-validation procedure of Section 4.4. By Pinsker's inequality it contains the Hoeffding interval $|\widehat R_S-R|\le\sqrt{\log(2/\delta)/(2m)}$, and it is much narrower when $R$ is close to $0$ or $1$.
--
--   **Formalization Note.** $\mathrm{kl}$ is written with Lean's real logarithm, which satisfies $0\cdot\log0=0$. No measurability of the event is required; the probability is Lean's outer measure.
-- source:
--   J. Langford, Tutorial on Practical Prediction Theory for Classification, JMLR 6 (2005), Section 3 (test set bound, relative-entropy form, two-sided); Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Two-sided relative-entropy confidence interval for the true error of a fixed hypothesis
evaluated on a hold-out sample (Langford 2005, test-set bound; Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4): for `0 < R(h) < 1`, with
probability at least `1 − δ`, `kl(R̂_S(h) ‖ R(h)) ≤ log(2/δ)/m`. -/
theorem holdout_error_kl_confidence_interval {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (hR0 : 0 < GeneralizationError D c h) (hR1 : GeneralizationError D c h < 1)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h * Real.log (EmpiricalError S c h / GeneralizationError D c h) +
            (1 - EmpiricalError S c h) *
              Real.log ((1 - EmpiricalError S c h) / (1 - GeneralizationError D c h)) ≤
            Real.log (2 / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
