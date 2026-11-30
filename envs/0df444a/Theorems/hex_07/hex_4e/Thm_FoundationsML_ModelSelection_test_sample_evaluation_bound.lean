-- Prove2me | Theorems.hex_07.hex_4e.Thm_FoundationsML_ModelSelection_test_sample_evaluation_bound
-- name    : FoundationsML.ModelSelection.test_sample_evaluation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:04:52.087855+00:00
-- url     : https://prove2.me/theorems/074e36ce-7603-4770-af56-5d9273a6ebd2
-- title:
--   Test-sample evaluation of a selected model: $|\widehat R_T(h_S)-R(h_S)|\le\sqrt{\log(2/\delta)/(2m_2)}$ w.p. $\ge1-\delta$
-- statement:
--   The error of the final model, however it was selected, is estimated without selection bias on an independent test sample.
--
--   Let $D$ be a probability distribution on a measurable space $X$ and $c:X\to\{-1,+1\}$ a measurable target. A sample $S\sim D^{m_1}$, used for training and model selection (for instance by $n$-fold cross-validation), produces a measurable $\{-1,+1\}$-valued hypothesis $h_S$. The map $S\mapsto h_S$ is arbitrary. An independent test sample $T\sim D^{m_2}$, $m_2\ge1$, is then drawn. For every $\delta\in(0,1)$, with probability at least $1-\delta$ over $(S,T)$,
--   $$\big|\widehat R_T(h_S)-R(h_S)\big|\le\sqrt{\frac{\log(2/\delta)}{2m_2}} .$$
--
--   Section 4.5 describes the protocol: the parameter is selected with $n$-fold cross-validation on the training sample, and the performance of the final hypothesis is then evaluated on a separate test sample. The bound involves no complexity or union-bound term, in contrast with the validation error of a selected model, which is optimistically biased (`holdout_min_validation_error_optimism`), because the test sample is independent of the selection.
--
--   **Formalization Note.** No measurability of $S\mapsto h_S$ is assumed. The probability of the (possibly non-measurable) event is Lean's outer measure on the product space, bounded via its $S$-sections.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.5 (model selection with n-fold cross-validation followed by evaluation on the test sample), p. 71; Hoeffding's inequality, Corollary 2.11

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Evaluation of a selected model on an independent test sample (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.5, p. 71): whatever
hypothesis `g S` is produced from the training/validation data `S`, an independent test sample
`T ∼ D^{m2}` gives `|R̂_T(g S) − R(g S)| ≤ sqrt(log(2/δ)/(2 m2))` with probability `≥ 1 − δ`. -/
theorem test_sample_evaluation_bound {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (m1 m2 : ℕ) (hm2 : 0 < m2)
    (g : (Fin m1 → X) → (X → ℝ))
    (hg : ∀ S x, g S x = 1 ∨ g S x = -1) (hg_meas : ∀ S, Measurable (g S))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) |
          |EmpiricalError p.2 c (g p.1) - GeneralizationError D c (g p.1)| ≤
            Real.sqrt (Real.log (2 / δ) / (2 * m2))}).toReal := by sorry

end FoundationsML.ModelSelection
