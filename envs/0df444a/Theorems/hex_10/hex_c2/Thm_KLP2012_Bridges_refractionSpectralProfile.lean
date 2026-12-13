-- Prove2me | Theorems.hex_10.hex_c2.Thm_KLP2012_Bridges_refractionSpectralProfile
-- name    : KLP2012.Bridges.refractionSpectralProfile
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:14:09.340315+00:00
-- url     : https://prove2.me/theorems/10c2b184-ac39-54a0-aa84-9438fb538ede
-- title:
--   Signed spectral representation of the refraction slope
-- statement:
--   Differentiate the finite shifted-scale integral and interchange the spectral and reserve integrations. The exponential terms cancel by the fitted coefficient.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.refractionSpectralProfile (μ : Measure ℝ) [IsFiniteMeasure μ] (V w : ℝ → ℝ)
    (hVm : Measurable V) (hwm : Measurable w)
    (hV0 : ∀ x<0,V x=0) (hVp : ∀ x≥0,0≤V x) (hVmon : MonotoneOn V (Ici 0))
    (hVc : ContinuousOn V (Ici 0)) (hVd : ContDiffOn ℝ 1 V (Ioi 0))
    (A r δ H B b : ℝ) (hb : 0≤b) (hr : 0<r) (hH : H≠0)
    (hE : ∀ x>0,V x=A*Real.exp (r*x)-(∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ))
    (hw : IntegrableOn w (Ioo (0:ℝ) b))
    (hcoef : r*(B-δ*(∫ y in Ioo (0:ℝ) b, Real.exp (-r*y)*w y))=δ*H*Real.exp (-r*b)) :
    let J (t : ℝ) := ∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*w y
    let G (t : ℝ) := δ*Real.exp (b*t)+(B/H)*t-(δ/H)*(t*J t)
    let u (x : ℝ) := (-δ)*Wbar V (x-b)+(B/H)*V x-(δ/H)*(∫ y in Ioo (0:ℝ) b,w y*V (x-y))
    Measurable G ∧ (∀ x>b,
      IntegrableOn (fun t=>Real.exp (-x*t)*G t) (Ioi (0:ℝ)) μ ∧
      IntegrableOn (fun t=>t*(Real.exp (-x*t)*G t)) (Ioi (0:ℝ)) μ ∧
      deriv u x=∫ t in Ioi (0:ℝ),Real.exp (-x*t)*G t ∂μ)  := by sorry
