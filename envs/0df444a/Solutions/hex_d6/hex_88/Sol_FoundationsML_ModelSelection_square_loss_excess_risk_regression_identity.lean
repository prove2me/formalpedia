-- Prove2me | solution 1 for FoundationsML.ModelSelection.square_loss_excess_risk_regression_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:06:35.110394+00:00
-- url     : https://prove2.me/submissions/18e00b98-ba4a-4ef1-96cf-5cd912e384ba

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => (1 + t) ^ 2) x (h x)) DX) :
    ExpectedPhiLoss DX η (fun t => (1 + t) ^ 2) h - ∫ x, 4 * η x * (1 - η x) ∂DX =
      ∫ x, (h x - (2 * η x - 1)) ^ 2 ∂DX := by
  have hpt : ∀ x, PhiLossPointwise η (fun t => (1 + t) ^ 2) x (h x) - 4 * η x * (1 - η x) =
      (h x - (2 * η x - 1)) ^ 2 := by
    intro x
    simp only [PhiLossPointwise]
    ring
  have hg_int : Integrable (fun x => 4 * η x * (1 - η x)) DX := by
    refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall ?_)
    intro x
    obtain ⟨h0, h1⟩ := hη x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (2 * η x - 1)]
  unfold ExpectedPhiLoss
  rw [← integral_sub hh_int hg_int]
  exact integral_congr_ae (Filter.Eventually.of_forall hpt)
