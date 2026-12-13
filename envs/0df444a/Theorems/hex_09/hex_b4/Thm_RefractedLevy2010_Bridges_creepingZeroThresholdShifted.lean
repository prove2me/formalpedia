-- Prove2me | Theorems.hex_09.hex_b4.Thm_RefractedLevy2010_Bridges_creepingZeroThresholdShifted
-- name    : RefractedLevy2010.Bridges.creepingZeroThresholdShifted
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:08:44.869904+00:00
-- url     : https://prove2.me/theorems/09b4f4aa-9d9d-5410-9eb9-71ebe5aa1c01
-- title:
--   The exact zero-threshold creeping cancellation in shifted-scale form
-- statement:
--   The exact zero-threshold creeping cancellation in shifted-scale form.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.creepingZeroThresholdShifted {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (δ x q r : ℝ) (hδ : Standing X δ) (hx : 0<x) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hr : IsRoot (fun θ=>X.ψ θ-δ*θ) q r)
    (hDn : ∀ᵐ y ∂(volume : Measure ℝ),0≤downDensity W V δ 0 r x y) :
    z W V q δ 0 x - q*tailLaplace W r 0/tailLaplace (deriv W) r 0*w W V δ 0 x 0 -
      (∫⁻ y,ENNReal.ofReal (downDensity W V δ 0 r x y)*X.ν (Iio 0 ∩ {z | y+z<0})).toReal =
      X.σ^2/2*(deriv V x-r*V x)  := by sorry
