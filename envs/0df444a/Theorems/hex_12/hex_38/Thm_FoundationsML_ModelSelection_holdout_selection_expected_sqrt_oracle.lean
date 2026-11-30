-- Prove2me | Theorems.hex_12.hex_38.Thm_FoundationsML_ModelSelection_holdout_selection_expected_sqrt_oracle
-- name    : FoundationsML.ModelSelection.holdout_selection_expected_sqrt_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:03.251696+00:00
-- url     : https://prove2.me/theorems/12389f68-87be-5677-840c-0258a764ea02
-- title:
--   Expected square-root oracle inequality: $\mathbb E[R(g_{\hat\jmath})]\le R(g_j)+\sqrt{2R(g_j)\log K/m}+2\log K/m$
-- statement:
--   A variance-sensitive bound on the expected error of hold-out (validation) selection among finitely many candidates.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets, fixed independently of the validation sample $S\sim D^m$, $m\ge1$. Let $\hat\jmath(S)$ be a measurable index minimizing the validation error, as in the cross-validation rule (4.7). Then for every candidate $j$,
--   $$\mathbb E_S\big[R(g_{\hat\jmath(S)})\big]\le R(g_j)+\sqrt{\frac{2\,R(g_j)\log K}{m}}+\frac{2\log K}{m}.$$
--
--   Taking $j$ to be the best candidate, the expected excess error of the selected hypothesis over $R^\ast=\min_jR(g_j)$ is at most $\sqrt{2R^\ast\log K/m}+2\log K/m$. This is of order $\sqrt{\log K/m}$ in general, as in the Hoeffding-based analysis of Section 4.4, but of order $\log K/m$ when $R^\ast$ is small, and $0$ when $K=1$.
--
--   **Formalization Note.** Measurability of $\hat\jmath$ is assumed so that $S\mapsto R(g_{\hat\jmath(S)})$ is a random variable.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, selection rule eq. (4.7)), pp. 68-71; multiplicative exponential-moment bounds of Appendix D, Jensen's inequality, and an optimized multiplicative constant

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected square-root oracle inequality for selecting among `K` fixed candidates by minimal
validation error (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Section 4.4, eq. (4.7)): for every candidate `j`,
`E[R(g_sel)] ≤ R(g_j) + √(2 R(g_j) log K / m) + 2 log K / m`. -/
theorem holdout_selection_expected_sqrt_oracle {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K) (hsel_meas : Measurable sel)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j)) (j : Fin K) :
    ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      GeneralizationError D c (g j) +
        Real.sqrt (2 * GeneralizationError D c (g j) * Real.log K / m) + 2 * Real.log K / m := by sorry

end FoundationsML.ModelSelection
