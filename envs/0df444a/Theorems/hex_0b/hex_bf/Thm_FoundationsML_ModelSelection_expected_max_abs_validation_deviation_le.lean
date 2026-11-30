-- Prove2me | Theorems.hex_0b.hex_bf.Thm_FoundationsML_ModelSelection_expected_max_abs_validation_deviation_le
-- name    : FoundationsML.ModelSelection.expected_max_abs_validation_deviation_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:56:52.800271+00:00
-- url     : https://prove2.me/theorems/0bbfe155-b777-59ba-b498-ded8ccb05409
-- title:
--   Expected maximal absolute validation deviation: $\mathbb E\max_j|R(g_j)-\widehat R_S(g_j)|\le\sqrt{\log(2K)/(2m)}$
-- statement:
--   The validation errors of $K$ fixed hypotheses estimate all their true errors simultaneously, to accuracy $\sqrt{\log(2K)/(2m)}$ in expectation.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target, and $g_0,\dots,g_{K-1}$, $K\ge1$, hypotheses with measurable disagreement sets. For a sample $S\sim D^m$ with $m\ge1$,
--   $$\mathop{\mathbb E}_{S\sim D^m}\Big[\max_{j<K}\big|R(g_j)-\widehat R_S(g_j)\big|\Big]\le\sqrt{\frac{\log(2K)}{2m}} .$$
--
--   This is the in-expectation form of the two-sided uniform deviation bound over the finitely many candidates compared on a validation sample in Section 4.4. It complements the one-sided bound `expected_max_validation_deviation_le`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (validation-sample deviations, Proposition 4.3, pp. 68-69); sub-Gaussian maximal inequality as in the proof of Massart's lemma (Theorem 3.7, p. 35)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Two-sided maximal inequality for validation deviations of finitely many fixed hypotheses
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4;
cf. Massart's lemma, Theorem 3.7): for `g 0, …, g (K−1)` and `S ∼ D^m`,
`E_S[max_j |R(g j) − R̂_S(g j)|] ≤ sqrt(log(2K) / (2m))`. -/
theorem expected_max_abs_validation_deviation_le {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, (⨆ j, |GeneralizationError D c (g j) - EmpiricalError S c (g j)|)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ Real.sqrt (Real.log (2 * K) / (2 * m)) := by sorry

end FoundationsML.ModelSelection
