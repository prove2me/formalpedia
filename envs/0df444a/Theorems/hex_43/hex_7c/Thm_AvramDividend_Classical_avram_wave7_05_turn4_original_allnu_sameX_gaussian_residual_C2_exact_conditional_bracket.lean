-- Prove2me | Theorems.hex_43.hex_7c.Thm_AvramDividend_Classical_avram_wave7_05_turn4_original_allnu_sameX_gaussian_residual_C2_exact_conditional_bracket
-- name    : AvramDividend.Classical.avram_wave7_05_turn4_original_allnu_sameX_gaussian_residual_C2_exact_conditional_bracket
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T17:04:49.719192+00:00
-- url     : https://prove2.me/theorems/437c730f-7650-41cd-a535-cdcb3520c9a8
-- title:
--   Exact original arbitrary-jump controlled C2 Gaussian same-X residual stopped conditional covariance bracket
-- statement:
--   Under the exact same original source Ω/P/filtration, arbitrary-ν X and a pathwise-linked ν=0 Gaussian residual Y with matching σ, the true ruin-masked controlled gradient G and Hessian H at any bounded genuine source stopping time have centred bilinear conditional covariance exactly zero after subtracting h X.σ² GH, assuming the explicit source integrability hypotheses.
-- source:
--   Proved original allnu stopped controlled gradient/Hessian predictability UUID 41b798ce-dc51-4499-a4c7-50320ffae570; Proved stopped ν=0 Gaussian bilinear compensated conditional bracket UUID 0b2a17a8-8210-45fb-a5c3-f79fd3542828; pathwise source-exact same-X Gaussian residual hypothesis.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_41.hex_b7.Thm_AvramDividend_Classical_avram_wave7_05_turn3_original_allnu_stopped_controlled_gradient_hessian_joint_predictable
import Theorems.hex_0b.hex_2a.Thm_AvramDividend_Classical_avram_wave6_03_original_rightCont_stopped_gaussian_bilinear_compensated_bracket_condExp_zero
import Theorems.hex_78.hex_51.Thm_AvramDividend_Classical_isStoppingTime_withTop_of_le_events

open MeasureTheory ProbabilityTheory Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem AvramDividend.Classical.avram_wave7_05_turn4_original_allnu_sameX_gaussian_residual_C2_exact_conditional_bracket
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (Y : SpectrallyNegativeLevy P 𝓕)
    (hYν : Y.ν = 0) (hYσ : Y.σ = X.σ)
    (Jsmall Jlarge : ℝ≥0 → Ω → ℝ)
    (hSourceDecomp : ∀ (t : ℝ≥0) (ω : Ω),
      X.X t ω = (t : ℝ) * X.c +
        (Y.X t ω - (t : ℝ) * Y.c) + Jsmall t ω + Jlarge t ω)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (q : ℝ) (T : ℝ≥0)
    (τ : Ω → ℝ≥0)
    (hτ : ∀ s : ℝ≥0, MeasurableSet[𝓕.rightCont s] {ω : Ω | τ ω ≤ s})
    (B : ℝ≥0) (hbounded : ∀ ω, τ ω ≤ B)
    (h : ℝ≥0) (G H : Ω → ℝ)
    (hGsource : G = stoppedValue (fun t ω =>
      if t ≤ T then
        (Real.exp (-(q * (t : ℝ))) *
          deriv w (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t)) *
        (if (t : ℝ≥0∞) ≤ ruinTime X x D ω then (1 : ℝ) else 0)
      else 0) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hHsource : H = stoppedValue (fun t ω =>
      if t ≤ T then
        (Real.exp (-(q * (t : ℝ))) *
          (let y := Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t
           if 0 < y ∧ ENNReal.ofReal y < C then iteratedDeriv 2 w y else 0)) *
        (if (t : ℝ≥0∞) ≤ ruinTime X x D ω then (1 : ℝ) else 0)
      else 0) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hGHInt : Integrable (fun ω => G ω * H ω) P)
    (hWeightedInt : Integrable (fun ω =>
      (G ω * H ω) *
        (Y.X (τ ω + h) ω - Y.X (τ ω) ω - (h : ℝ) * Y.c) ^ 2) P) :
    let V : Ω → ℝ := fun ω =>
      Y.X (τ ω + h) ω - Y.X (τ ω) ω - (h : ℝ) * Y.c
    P[(fun ω => (G ω * V ω) * (H ω * V ω) -
      ((h : ℝ) * X.σ ^ 2) * (G ω * H ω)) |
      (isStoppingTime_withTop_of_le_events τ hτ).measurableSpace]
      =ᵐ[P] (fun _ => (0 : ℝ)) := by sorry
