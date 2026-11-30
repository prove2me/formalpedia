-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitMeanMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:18:52.957439+00:00
-- url     : https://prove2.me/submissions/a724ffd1-1da5-4c5f-91e7-a98a8b71a1e7

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A common measurable path representative makes the mean measurable in
the target, even when each target has a different exceptional null set. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : AEMeasurable (fun w t => X t w) P)
    (g : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞) (hg : Measurable g)
    (he : ∀ x : ℝ, ∀ᵐ w ∂P, g (x, fun t => X t w) =
      ⨆ t : Ioi (0 : ℝ≥0),
        if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) :
    Measurable (fun x : ℝ => ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) := by
  let ν := P.map (fun w t => X t w)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hX
  have hh : (fun x : ℝ => ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) =
      fun x : ℝ => ∫⁻ y, g (x, y) ∂ν := by
    funext x
    calc
      _ = ∫⁻ w, g (x, fun t => X t w) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [he x] with w hw using hw.symm
      _ = _ := (lintegral_map' (hg.comp (measurable_prodMk_left (x := x))).aemeasurable hX).symm
  rw [hh]
  exact hg.lintegral_prod_right'
