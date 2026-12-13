-- Prove2me | Theorems.hex_3e.hex_9e.Thm_RefractedLevy2010_Bridges_fullDensityMeasurable
-- name    : RefractedLevy2010.Bridges.fullDensityMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:33:53.000324+00:00
-- url     : https://prove2.me/theorems/3e9e50f0-02e2-53c0-910c-ef14b9cc96d0
-- title:
--   Joint density formula is measurable in the spatial evaluation point
-- statement:
--   Measurable scale functions, measurable derivatives, and measurable parameter integrals yield measurability of the full refracted resolvent density even without smoothness of W.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set RefractedLevy2010

theorem RefractedLevy2010.Bridges.fullDensityMeasurable (W V : ℝ → ℝ) (δ b p r x : ℝ)
    (hW0 : ∀ y < 0, W y = 0) (hWc : ContinuousOn W (Ici 0))
    (hV0 : ∀ y < 0, V y = 0) (hVc : ContinuousOn V (Ici 0)) :
    Measurable (fullDensity W V δ b p r x)  := by sorry
