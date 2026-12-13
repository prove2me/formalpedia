-- Prove2me | Theorems.hex_32.hex_1b.Thm_KLP2012_Bridges_zeroThresholdSlopeMixture
-- name    : KLP2012.Bridges.zeroThresholdSlopeMixture
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:05:34.334797+00:00
-- url     : https://prove2.me/theorems/321b5cdf-b3e6-5aa4-8a98-1990ee5fc485
-- title:
--   The zero-threshold slope is a decreasing Laplace mixture
-- statement:
--   Differentiate the shifted scale mixture; the growing exponential cancels and leaves a positive combination of two decreasing Laplace integrals.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.zeroThresholdSlopeMixture (V : ℝ → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hV0 : ∀ t<0,V t=0) (hVp : ∀ t≥0,0≤V t)
    (hVcont : ContinuousOn V (Ici 0)) (hVm : MonotoneOn V (Ici 0))
    (A r δ : ℝ) (hr : 0<r) (hδ : 0≤δ)
    (hE : ∀ x>0,V x=A*Real.exp (r*x)-(∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ)) :
    let u (x : ℝ) := (δ/r)*V x+(-δ)*Wbar V x
    AntitoneOn (deriv u) (Ioi 0) ∧
    ∀ x > 0, deriv u x=(δ/r)*deriv V x-δ*V x  := by sorry
