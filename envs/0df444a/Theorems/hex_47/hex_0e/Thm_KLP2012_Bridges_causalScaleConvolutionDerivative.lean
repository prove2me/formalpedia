-- Prove2me | Theorems.hex_47.hex_0e.Thm_KLP2012_Bridges_causalScaleConvolutionDerivative
-- name    : KLP2012.Bridges.causalScaleConvolutionDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:44:35.710666+00:00
-- url     : https://prove2.me/theorems/470e83d9-1c31-5f79-bc5e-0c0a0b80338c
-- title:
--   A convolution with an absolutely continuous scale has the exact boundary-corrected derivative
-- statement:
--   A convolution with an absolutely continuous scale has the exact boundary-corrected derivative.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.causalScaleConvolutionDerivative (F V : ℝ → ℝ) (hF : Monotone F) (hFn : ∀ y,0≤F y)
    (hF0 : ∀ y<0,F y=0) (hFc : ContinuousOn F (Ici 0)) (hV : Monotone V) (hVc : ContinuousOn V (Ici 0))
    (hI : ∀ z≥0,IntegrableOn (deriv V) (Ioc 0 z))
    (hP : ∀ z≥0,V z=V 0+∫ y in Ioc (0:ℝ) z,deriv V y)
    (x : ℝ) (hx : 0<x) :
    HasDerivAt (fun z=>∫ s in Ioc (0:ℝ) z,F s*V (z-s))
      (V 0*F x+∫ s in Ioi (0:ℝ),deriv V s*F (x-s)) x  := by sorry
