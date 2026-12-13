-- Prove2me | Theorems.hex_43.hex_e7.Thm_RefractedLevy2010_Bridges_refractedMovingKernelLimit
-- name    : RefractedLevy2010.Bridges.refractedMovingKernelLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:08.468745+00:00
-- url     : https://prove2.me/theorems/43e7f640-11ed-5350-be8e-7cf25b5dbb20
-- title:
--   Joint convergence of the scale convolution with moving lower arguments
-- statement:
--   Joint convergence of the scale convolution with moving lower arguments.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.refractedMovingKernelLimit (W V : ℝ → ℝ) (δ b x y : ℝ) (X Y : ℕ → ℝ)
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y))
    (hy : y ≤ b) (hYn : ∀ᶠ n in atTop,Y n ≤ b)
    (hW : Continuous W) (hV : Continuous V) (hV0 : ∀ t<0,V t=0)
    (hVn : ∀ t,0≤V t) (hVm : Monotone V)
    (hD : ∀ L ≥ (0:ℝ),IntegrableOn (deriv W) (Ioc 0 L))
    (hDn : ∀ t,0≤deriv W t) :
    Tendsto (fun n => w W V δ b (X n) (Y n)) atTop (𝓝 (w W V δ b x y))  := by sorry
