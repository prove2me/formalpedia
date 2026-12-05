-- Prove2me | Theorems.hex_1a.hex_16.Thm_Kyprianou_Ch08_StageB_discountedRestartProductReward
-- name    : Kyprianou.Ch08.StageB.discountedRestartProductReward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:17:30.888803+00:00
-- url     : https://prove2.me/theorems/1a1614e7-cebe-5b9a-9462-63583be8cdc8
-- title:
--   Stopped-time weighted fresh-path reward from product law
-- statement:
--   A stopped time and deficit pair independent of the fresh path supports the reward evaluated at the random deficit, while the stopped-time discount remains a multiplicative factor in the conditional expectation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

/-- Integrating a fresh-path reward against a stopped time/deficit pair
    preserves the stopped-time factor and replaces the fresh-path
    reward by its section expectation at the observed deficit. -/

theorem Kyprianou.Ch08.StageB.discountedRestartProductReward {Ω U V : Type} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ρ : Measure V) [IsProbabilityMeasure ρ]
    (R : Ω → U) (Z : Ω → ℝ) (Y : Ω → V)
    (hR : Measurable R) (hZ : Measurable Z) (hY : Measurable Y)
    (hLaw : μ.map (fun w => ((R w,Z w),Y w)) =
      (μ.map (fun w => (R w,Z w))).prod ρ)
    (hPos : ∀ᵐ w ∂μ, 0 ≤ Z w)
    (W : U → ℝ≥0∞) (hW : Measurable W)
    (K : ℝ × V → ℝ≥0∞) (hK : Measurable K)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (hF : ∀ z : ℝ, 0 ≤ z → (∫⁻ y, K (z,y) ∂ρ) = g z) :
    (∫⁻ w, W (R w) * K (Z w,Y w) ∂μ) =
      ∫⁻ w, W (R w) * g (Z w) ∂μ := by sorry
