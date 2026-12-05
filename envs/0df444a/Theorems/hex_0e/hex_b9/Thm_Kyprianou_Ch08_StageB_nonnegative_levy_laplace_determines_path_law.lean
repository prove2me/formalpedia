-- Prove2me | Theorems.hex_0e.hex_b9.Thm_Kyprianou_Ch08_StageB_nonnegative_levy_laplace_determines_path_law
-- name    : Kyprianou.Ch08.StageB.nonnegative_levy_laplace_determines_path_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:36.59718+00:00
-- url     : https://prove2.me/theorems/0eb990ab-5258-5e73-a665-7cf0db39b2f7
-- title:
--   Nonnegative Lévy Laplace marginals determine the whole path law
-- statement:
--   If two nonnegative real Lévy processes have the same Laplace transforms at each time for every positive argument, their raw path laws coincide.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_b2.hex_5a.Thm_Kyprianou_Ch08_StageB_p2m81_finite_measure_eq_of_positive_laplace_eq_public
import Theorems.hex_ec.hex_ab.Thm_Kyprianou_Ch02_levyWholePathLawEqOfMarginalLawsV1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

/-- Laplace-transform agreement at every time determines the whole
path law of nonnegative real Lévy processes. -/

theorem Kyprianou.Ch08.StageB.nonnegative_levy_laplace_determines_path_law {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Λ → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hXpos : ∀ t, 0 ≤ᵐ[P] X t) (hYpos : ∀ t, 0 ≤ᵐ[Q] Y t)
    (hLap : ∀ (t : ℝ≥0) (q : ℝ), 0 < q →
      (∫ w, Real.exp (-q * X t w) ∂P) = ∫ w, Real.exp (-q * Y t w) ∂Q) :
    P.map (fun w t => X t w) = Q.map (fun w t => Y t w) := by sorry
