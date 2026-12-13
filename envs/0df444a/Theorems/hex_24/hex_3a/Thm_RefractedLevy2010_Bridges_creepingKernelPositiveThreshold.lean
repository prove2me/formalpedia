-- Prove2me | Theorems.hex_24.hex_3a.Thm_RefractedLevy2010_Bridges_creepingKernelPositiveThreshold
-- name    : RefractedLevy2010.Bridges.creepingKernelPositiveThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:07:44.092804+00:00
-- url     : https://prove2.me/theorems/243a5f43-d9b6-5db5-a1b3-31ebae9e2463
-- title:
--   The exact creeping cancellation at a positive refraction threshold
-- statement:
--   The exact creeping cancellation at a positive refraction threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem RefractedLevy2010.Bridges.creepingKernelPositiveThreshold {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x q r B : ℝ) (hδ : Standing X δ) (hb : 0<b) (hx : 0<x) (hq : 0<q) (hr : 0<r)
    (hrψ : X.ψ r-q=δ*r) (hRay : ∀ θ>B,q<X.ψ θ)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hDen : tailLaplace (deriv W) r b≠0)
    (hDn : ∀ᵐ y ∂(volume : Measure ℝ),0≤downDensity W V δ b r x y)
    (hLip : ∀ a b,0<a → a≤b → ∃ K : ℝ≥0,LipschitzOnWith K W (Icc a b))
    (hWc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval W a d)
    (hVc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval V a d)
    (hConv : ∀ t>0,V t=W t+δ*(V 0*W t+(∫ z in (0:ℝ)..t,deriv V z*W (t-z))))
    (hD : ContinuousOn (fun x => (X.σ^2/2)*deriv W x) (Ioi 0))
    (h0 : (X.σ^2/2)*W 0=0)
    (hDac : X.σ≠0 → ∀ t≥b,AbsolutelyContinuousOnInterval (deriv W) b t)
    (hDdif : X.σ≠0 → ∀ t>0,DifferentiableAt ℝ (deriv W) t)
    (hDC : X.σ≠0 → IntervalIntegrable (fun z => V (x-z)*iteratedDeriv 2 W z) volume b x)
    (hDI : X.σ≠0 → IntegrableOn (fun z => Real.exp (-r*z)*iteratedDeriv 2 W z) (Ioi b)) :
    z W V q δ b x - q*tailLaplace W r b/tailLaplace (deriv W) r b*w W V δ b x 0 -
      (∫⁻ y,ENNReal.ofReal (downDensity W V δ b r x y)*X.ν (Iio 0 ∩ {z | y+z<0})).toReal =
      X.σ^2/2*(deriv W x+δ*(∫ z in b..x,V (x-z)*iteratedDeriv 2 W z)-
        tailLaplace (iteratedDeriv 2 W) r b/tailLaplace (deriv W) r b*w W V δ b x 0)  := by sorry
