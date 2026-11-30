-- Prove2me | Theorems.hex_11.hex_dc.Thm_FoundationsML_ModelSelection_holdout_error_kl_test_set_bound_upper
-- name    : FoundationsML.ModelSelection.holdout_error_kl_test_set_bound_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:12:36.84875+00:00
-- url     : https://prove2.me/theorems/11dc8bc4-05ea-59cf-83f6-fa40d0101512
-- title:
--   Relative-entropy test-set bound (upper side): w.p. $\ge1-\delta$, $\widehat R_S\ge R\Rightarrow\mathrm{kl}(\widehat R_S\|R)\le\log(1/\delta)/m$
-- statement:
--   A relative-entropy confidence bound that keeps the hold-out error of a fixed hypothesis from overestimating its true error.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R=R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$, assumed to satisfy $R>0$. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S=\widehat R_S(h)$ be the empirical error on $S$. Then for every $\delta>0$, with probability at least $1-\delta$,
--   $$\widehat R_S\ge R\ \Longrightarrow\ \mathrm{kl}\big(\widehat R_S\,\big\|\,R\big)\le\frac{\log(1/\delta)}{m},\qquad\mathrm{kl}(q\,\|\,R)=q\log\frac qR+(1-q)\log\frac{1-q}{1-R}.$$
--
--   Together with `holdout_error_kl_test_set_bound` (the lower side), this gives the two-sided relative-entropy confidence interval $\{p:\mathrm{kl}(\widehat R_S\|p)\le\log(2/\delta)/m\}$ for the true error of a hypothesis evaluated on held-out data, as in the cross-validation procedure of Section 4.4.
--
--   **Formalization Note.** $\mathrm{kl}$ is written with Lean's real logarithm, which satisfies $0\cdot\log0=0$; in particular $\mathrm{kl}(1\|R)=\log(1/R)$. No measurability of the event is required; the probability is Lean's outer measure.
-- source:
--   J. Langford, Tutorial on Practical Prediction Theory for Classification, JMLR 6 (2005), Section 3 (test set bound and its relative-entropy Chernoff relaxation, upper side); Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Upper-side relative-entropy test-set bound for the hold-out error of a fixed hypothesis
(Langford 2005, relative-entropy Chernoff bound; Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.4): if `R(h) > 0`, then with probability at least
`1 − δ`, either `R̂_S(h) < R(h)` or `kl(R̂_S(h) ‖ R(h)) ≤ log(1/δ)/m`. -/
theorem holdout_error_kl_test_set_bound_upper {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (hR0 : 0 < GeneralizationError D c h) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | GeneralizationError D c h ≤ EmpiricalError S c h →
          EmpiricalError S c h * Real.log (EmpiricalError S c h / GeneralizationError D c h) +
            (1 - EmpiricalError S c h) *
              Real.log ((1 - EmpiricalError S c h) / (1 - GeneralizationError D c h)) ≤
            Real.log (1 / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
