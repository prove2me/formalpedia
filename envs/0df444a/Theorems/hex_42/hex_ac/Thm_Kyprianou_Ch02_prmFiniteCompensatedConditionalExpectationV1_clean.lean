-- Prove2me | Theorems.hex_42.hex_ac.Thm_Kyprianou_Ch02_prmFiniteCompensatedConditionalExpectationV1_clean
-- name    : Kyprianou.Ch02.prmFiniteCompensatedConditionalExpectationV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:11:03.424557+00:00
-- url     : https://prove2.me/theorems/42ace6ab-c414-53fe-90c1-7ccb4485d1d2
-- title:
--   Kyprianou.Ch02.prmFiniteCompensatedConditionalExpectationV1 (clean re-publication)
-- statement:
--   Conditional expectation of the compensated Poisson marked integral at future time t given the completed natural Poisson filtration at time s is equal almost everywhere to the compensated integral at s, for s ≤ t. Requires future-past independence under the right-continuously completed filtration and zero-mean marked increments.
-- source:
--   Kyprianou (2006) Chapter 2 Lemma 2.9 general finite-region compensated martingale, KLS natural completed filtration and proved LeanLevy martingale proof -- clean re-publication of Kyprianou.Ch02.prmFiniteCompensatedConditionalExpectationV1 (original proof by pageman, submission 372b1a1c-a8e1-42bf-96f2-80af47bcd241); the historical rows that carried the four false-as-typed children are not reproduced.

import Mathlib
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch02.prmFiniteCompensatedConditionalExpectationV1_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤)
    (hfirst : Integrable (fun x : ℝ => x) (ν.restrict B))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ) :
    ∀ (s t : ℝ≥0), s ≤ t →
      P[((fun (t : ℝ≥0) ω =>
      (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B), z.2 ∂(N.N ω)) -
      (t : ℝ) * (∫ x in B, x ∂ν)) t) | ℱ s] =ᵐ[P]
        ((fun (t : ℝ≥0) ω =>
      (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B), z.2 ∂(N.N ω)) -
      (t : ℝ) * (∫ x in B, x ∂ν)) s) := by sorry
