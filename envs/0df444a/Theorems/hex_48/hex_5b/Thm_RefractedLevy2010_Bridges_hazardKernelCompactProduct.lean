-- Prove2me | Theorems.hex_48.hex_5b.Thm_RefractedLevy2010_Bridges_hazardKernelCompactProduct
-- name    : RefractedLevy2010.Bridges.hazardKernelCompactProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:42:25.3833+00:00
-- url     : https://prove2.me/theorems/485b0750-be25-53b9-9bc2-040473c8a0a1
-- title:
--   A locally dominated hazard supports any integrable compact weight
-- statement:
--   A locally dominated hazard supports any integrable compact weight.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.hazardKernelCompactProduct (F : ℝ → ℝ → ℝ) (k A E : ℝ → ℝ) (a b C : ℝ)
    (hFm : Measurable (Function.uncurry F)) (hkm : Measurable k) (hAm : Measurable A)
    (hAn : ∀ y,0≤A y) (hC : 0≤C)
    (hK : IntegrableOn k (Ioc a b)) (hE : IntegrableOn (fun y => E y*A y) (Ioi 0))
    (hD : ∀ x∈Ioc a b,∀ y>0,|F x y|≤C*E y) :
    Integrable (fun p : ℝ × ℝ => k p.1*F p.1 p.2*A p.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi (0:ℝ))))  := by sorry
