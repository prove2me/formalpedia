-- Prove2me | Theorems.hex_45.hex_8f.Thm_FoundationsML_ModelSelection_holdout_error_kl_chernoff_upper
-- name    : FoundationsML.ModelSelection.holdout_error_kl_chernoff_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:30:46.447217+00:00
-- url     : https://prove2.me/theorems/458f6cd9-e83d-5ed6-88b4-03958e8d22d5
-- title:
--   Chernoff–Hoeffding KL bound for the hold-out error: $\mathbb P[\widehat R_S(h)\ge q]\le e^{-m\,\mathrm{kl}(q\|R(h))}$
-- statement:
--   The sharpest exponential bound on the probability that the hold-out error of a fixed hypothesis overestimates its true error.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R=R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S(h)$ be the empirical (hold-out) error on $S$. Then for every $q$ with $0<R\le q<1$,
--   $$\mathop{\mathbb P}_{S\sim D^m}\big[\widehat R_S(h)\ge q\big]\le\exp\big(-m\,\mathrm{kl}(q\,\|\,R)\big),\qquad\mathrm{kl}(q\,\|\,R)=q\log\frac qR+(1-q)\log\frac{1-q}{1-R},$$
--   where $\mathrm{kl}$ is the relative entropy between Bernoulli distributions with parameters $q$ and $R$.
--
--   This is the Chernoff bound with the optimal exponential parameter. By Pinsker's inequality, $\mathrm{kl}(q\|R)\ge2(R-q)^2$, so it implies the one-sided Hoeffding bound used in Section 4.4. Together with `holdout_error_kl_chernoff_lower`, it gives a two-sided relative-entropy confidence region for $R(h)$ around $\widehat R_S(h)$.
--
--   **Formalization Note.** The boundary cases are excluded. For $q=1$ the exact value $R^m$ is the probability of misclassifying every sample point; for $R=0$ the event $\{\widehat R_S\ge q\}$ with $q>0$ is null.
-- source:
--   W. Hoeffding, Probability inequalities for sums of bounded random variables, JASA 58 (1963), Theorem 1 (relative-entropy form, upper tail); Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (Chernoff bounds) and Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Relative-entropy (Chernoff–Hoeffding) upper-tail bound for the hold-out error of a fixed
hypothesis (Hoeffding 1963, Theorem 1; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Appendix D and Section 4.4): for `0 < R(h) ≤ q < 1`,
`P[R̂_S(h) ≥ q] ≤ exp(−m·kl(q ‖ R(h)))`. -/
theorem holdout_error_kl_chernoff_upper {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (q : ℝ) (hR0 : 0 < GeneralizationError D c h) (hRq : GeneralizationError D c h ≤ q)
    (hq1 : q < 1) :
    (Measure.pi (fun _ : Fin m => D) {S | q ≤ EmpiricalError S c h}).toReal ≤
      Real.exp (-(m * (q * Real.log (q / GeneralizationError D c h) +
        (1 - q) * Real.log ((1 - q) / (1 - GeneralizationError D c h))))) := by sorry

end FoundationsML.ModelSelection
