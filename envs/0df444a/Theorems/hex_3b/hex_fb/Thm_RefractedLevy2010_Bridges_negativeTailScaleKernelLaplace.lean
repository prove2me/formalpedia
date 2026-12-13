-- Prove2me | Theorems.hex_3b.hex_fb.Thm_RefractedLevy2010_Bridges_negativeTailScaleKernelLaplace
-- name    : RefractedLevy2010.Bridges.negativeTailScaleKernelLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:40:46.99341+00:00
-- url     : https://prove2.me/theorems/3bfbc226-09c0-5d9b-b102-26e9898880f3
-- title:
--   Laplace transform of the renormalized classical jump hazard against a scale function
-- statement:
--   Laplace transform of the renormalized classical jump hazard against a scale function.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.negativeTailScaleKernelLaplace (W A : ℝ → ℝ) (hWm : Measurable W) (hAm : Measurable A)
    (hWn : ∀ z,0≤W z) (hAn : ∀ z,0≤A z) (hW0 : ∀ z<0,W z=0) (hWmon : Monotone W)
    (r θ : ℝ) (hr : 0<r) (hθ : 0<θ)
    (hL : IntegrableOn (fun x => Real.exp (-θ*x)*W x) (Ioi 0))
    (hA₁ : IntegrableOn (fun y => (Real.exp (-r*y)-Real.exp (-(r+θ)*y))*A y) (Ioi 0))
    (hA₂ : IntegrableOn (fun y => (Real.exp (-θ*y)-Real.exp (-(r+θ)*y))*A y) (Ioi 0)) :
    let H (x : ℝ) := ∫ y in Ioi (0:ℝ),(Real.exp (-r*y)*W x-W (x-y))*A y
    IntegrableOn (fun x => Real.exp (-θ*x)*H x) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ),Real.exp (-θ*x)*H x)
      = tailLaplace W θ 0*(∫ y in Ioi (0:ℝ),(Real.exp (-r*y)-Real.exp (-θ*y))*A y)  := by sorry
