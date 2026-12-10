-- Prove2me | Theorems.hex_42.hex_69.Thm_Mata2024_Bridges_independentRestrictedProductLaw
-- name    : Mata2024.Bridges.independentRestrictedProductLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:30:24.570623+00:00
-- url     : https://prove2.me/theorems/42692c7b-0b12-5447-8184-62c4ca64ca0a
-- title:
--   Independent Restricted Product Law
-- statement:
--   Independent Restricted Product Law. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Mata2024.Bridges.independentRestrictedProductLaw {Ω U V W : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → U) (Y : Ω → V)
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (A : Set U) (hA : MeasurableSet A) (f : U → W) (hf : Measurable f) :
    (P.restrict (X ⁻¹' A)).map (fun ω => (f (X ω),Y ω)) =
      ((P.restrict (X ⁻¹' A)).map (f ∘ X)).prod (P.map Y) := by sorry
