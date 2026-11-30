-- Prove2me | Theorems.hex_44.hex_0e.Thm_FoundationsML_ModelSelection_holdout_finite_class_factor_two_bound
-- name    : FoundationsML.ModelSelection.holdout_finite_class_factor_two_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:03:43.125217+00:00
-- url     : https://prove2.me/theorems/440e1253-b18e-59aa-852b-db3fcc062899
-- title:
--   Factor-two fast-rate bound over $K$ candidates: $R(g_j)\le2\widehat R_S(g_j)+2\log(K/\delta)/m$
-- statement:
--   A simple fast-rate guarantee: up to a factor $2$, the validation error controls the true error of every candidate at the rate $\log(K/\delta)/m$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets, fixed independently of the hold-out sample $S\sim D^m$, $m\ge1$. Write $R(g)=\mathbb P_{x\sim D}[g(x)\ne c(x)]$ and $\widehat R_S(g)$ for the empirical error on $S$. Then for every $\delta>0$, with probability at least $1-\delta$, simultaneously for all $j$,
--   $$R(g_j)\le2\,\widehat R_S(g_j)+\frac{2\log(K/\delta)}{m}.$$
--
--   In particular, the candidate selected by minimizing the validation error in the cross-validation procedure of Section 4.4 satisfies $R(g_{\hat\jmath})\le2\min_j\widehat R_S(g_j)+2\log(K/\delta)/m$. The deviation term is $O(\log(K/\delta)/m)$, not the $O(\sqrt{\log(K/\delta)/m})$ of the Hoeffding-based analysis, at the price of the factor $2$. This is the high-probability counterpart of `holdout_selection_expected_fast_rate`.
--
--   **Formalization Note.** For $K=0$ the event is the whole sample space. No measurability of the joint event is required; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation), pp. 68-71; exponential-moment (Chernoff) argument of Appendix D with a union bound over K candidates

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Uniform "factor-two" fast-rate bound over `K` fixed candidates evaluated on a hold-out sample
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4;
exponential-moment argument of Appendix D): with probability at least `1 − δ`, for all `j`,
`R(g_j) ≤ 2 R̂_S(g_j) + 2 log(K/δ)/m`. -/
theorem holdout_finite_class_factor_two_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, GeneralizationError D c (g j) ≤
          2 * EmpiricalError S c (g j) + 2 * Real.log (K / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
