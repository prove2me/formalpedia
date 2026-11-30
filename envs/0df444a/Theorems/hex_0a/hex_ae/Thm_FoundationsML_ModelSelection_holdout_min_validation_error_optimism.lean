-- Prove2me | Theorems.hex_0a.hex_ae.Thm_FoundationsML_ModelSelection_holdout_min_validation_error_optimism
-- name    : FoundationsML.ModelSelection.holdout_min_validation_error_optimism
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:17:45.089753+00:00
-- url     : https://prove2.me/theorems/0aae93ab-5d85-5f21-b174-734acf075280
-- title:
--   Optimism of the minimal validation error: $0\le\min_jR(g_j)-\mathbb E[\min_j\widehat R_S(g_j)]\le\sqrt{\log K/(2m)}$
-- statement:
--   The smallest validation error among $K$ candidates underestimates the best true error, but by at most $\sqrt{\log K/(2m)}$ in expectation.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target, and $g_0,\dots,g_{K-1}$, $K\ge1$, hypotheses with measurable disagreement sets $\{g_j\ne c\}$, chosen independently of the validation sample $S\sim D^m$, $m\ge1$. Then
--   $$0\ \le\ \min_{j<K}R(g_j)-\mathop{\mathbb E}_{S\sim D^m}\Big[\min_{j<K}\widehat R_S(g_j)\Big]\ \le\ \sqrt{\frac{\log K}{2m}} .$$
--
--   The left inequality is the validation-sample analogue of the left inequality of Exercise 4.1 (Eq. 4.13). The validation error of the model chosen by cross-validation (Eq. 4.7) is an optimistically biased estimate of its quality. This is why Section 4.5 evaluates the selected model on a separate test sample. The right inequality quantifies the bias: it grows only logarithmically with the number $K$ of parameter values compared, and vanishes when $K=1$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Sections 4.4-4.5 (selection by validation error, Eq. 4.7; evaluation on a separate test sample, p. 71) and Exercise 4.1 (Eq. 4.13); sub-Gaussian maximal inequality (cf. Massart's lemma, Theorem 3.7)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Optimism of the minimal validation error over `K` candidates (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Sections 4.4–4.5 and Exercise 4.1):
for fixed hypotheses `g 0, …, g (K−1)` and a validation sample `S ∼ D^m`,
`0 ≤ min_j R(g j) − E_S[min_j R̂_S(g j)] ≤ sqrt(log K / (2m))`. -/
theorem holdout_min_validation_error_optimism {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    0 ≤ (⨅ j, GeneralizationError D c (g j)) -
        ∫ S, (⨅ j, EmpiricalError S c (g j)) ∂(Measure.pi (fun _ : Fin m => D)) ∧
    (⨅ j, GeneralizationError D c (g j)) -
        ∫ S, (⨅ j, EmpiricalError S c (g j)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      Real.sqrt (Real.log K / (2 * m)) := by sorry

end FoundationsML.ModelSelection
