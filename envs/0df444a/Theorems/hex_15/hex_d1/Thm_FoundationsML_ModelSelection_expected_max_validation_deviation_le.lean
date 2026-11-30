-- Prove2me | Theorems.hex_15.hex_d1.Thm_FoundationsML_ModelSelection_expected_max_validation_deviation_le
-- name    : FoundationsML.ModelSelection.expected_max_validation_deviation_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:43.298413+00:00
-- url     : https://prove2.me/theorems/15d1c526-3886-5e94-bbf9-13185097af22
-- title:
--   Expected maximal validation deviation: $\mathbb E\max_j(R(g_j)-\widehat R_S(g_j))\le\sqrt{\log K/(2m)}$
-- statement:
--   The expected largest one-sided deviation between true and validation errors of $K$ fixed hypotheses is at most $\sqrt{\log K/(2m)}$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target, and $g_0,\dots,g_{K-1}$, $K\ge1$, hypotheses with measurable disagreement sets $\{g_j\ne c\}$. For a sample $S\sim D^m$ with $m\ge1$,
--   $$\mathop{\mathbb E}_{S\sim D^m}\Big[\max_{j<K}\big(R(g_j)-\widehat R_S(g_j)\big)\Big]\le\sqrt{\frac{\log K}{2m}} .$$
--
--   This is the in-expectation counterpart of the union-bound argument used for the validation sample in Section 4.4 (Proposition 4.3 and Theorem 4.4), for finitely many candidates. It controls by how much the validation error can underestimate the true error of a candidate selected using the same validation sample.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (validation sample deviations, Proposition 4.3 and Theorem 4.4, pp. 68-70); sub-Gaussian maximal inequality as in the proof of Massart's lemma (Theorem 3.7, p. 35)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Maximal inequality for validation deviations of finitely many fixed hypotheses (Mohri,
Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4; cf.
Massart's lemma, Theorem 3.7): for `g 0, …, g (K−1)` and `S ∼ D^m`,
`E_S[max_j (R(g j) − R̂_S(g j))] ≤ sqrt(log K / (2m))`. -/
theorem expected_max_validation_deviation_le {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, (⨆ j, (GeneralizationError D c (g j) - EmpiricalError S c (g j)))
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ Real.sqrt (Real.log K / (2 * m)) := by sorry

end FoundationsML.ModelSelection
