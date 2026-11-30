-- Prove2me | Theorems.hex_3c.hex_34.Thm_FoundationsML_ModelSelection_holdout_selected_expected_error_le
-- name    : FoundationsML.ModelSelection.holdout_selected_expected_error_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:50:12.008382+00:00
-- url     : https://prove2.me/theorems/3c3408d7-9feb-57b6-835e-6ec96a3142ee
-- title:
--   Expected error of the validation-selected candidate: $\mathbb E[R(g_{\hat\jmath})]\le\min_jR(g_j)+\sqrt{\log K/(2m)}$
-- statement:
--   In expectation, selection by validation error loses at most $\sqrt{\log K/(2m)}$ relative to the best of $K$ candidates.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target, and $g_0,\dots,g_{K-1}$, $K\ge1$, hypotheses with measurable disagreement sets, fixed independently of the validation sample $S\sim D^m$, $m\ge1$. Let $\hat\jmath(S)$ be a measurable selector returning a candidate with least validation error, $\widehat R_S(g_{\hat\jmath(S)})\le\widehat R_S(g_j)$ for all $j$ (the rule (4.7)). Then
--   $$\mathop{\mathbb E}_{S\sim D^m}\Big[R\big(g_{\hat\jmath(S)}\big)\Big]\le\min_{j<K}R(g_j)+\sqrt{\frac{\log K}{2m}} .$$
--
--   This is the in-expectation companion of the high-probability guarantee for cross-validation over a finite parameter grid. The constant is half of what a two-sided deviation argument gives, because the minimal validation error is itself optimistically biased (`holdout_min_validation_error_optimism`).
--
--   **Formalization Note.** Measurability of the selector is assumed so that $S\mapsto R(g_{\hat\jmath(S)})$ is integrable; a least-index minimizer is one such selector.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Sections 4.4-4.5 (cross-validation selection rule Eq. 4.7, pp. 68-71); sub-Gaussian maximal inequality as in Massart's lemma (Theorem 3.7)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected true error of the hypothesis selected by validation error (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Sections 4.4–4.5, Eq. (4.7)): if a
measurable selector `sel S` minimizes the validation error over `g 0, …, g (K−1)`, then
`E_S[R(g (sel S))] ≤ min_j R(g j) + sqrt(log K / (2m))`. -/
theorem holdout_selected_expected_error_le {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (sel : (Fin m → X) → Fin K) (hsel_meas : Measurable sel)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j)) :
    ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      (⨅ j, GeneralizationError D c (g j)) + Real.sqrt (Real.log K / (2 * m)) := by sorry

end FoundationsML.ModelSelection
