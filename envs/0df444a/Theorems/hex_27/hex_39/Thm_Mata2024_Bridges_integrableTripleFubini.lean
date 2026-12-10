-- Prove2me | Theorems.hex_27.hex_39.Thm_Mata2024_Bridges_integrableTripleFubini
-- name    : Mata2024.Bridges.integrableTripleFubini
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:32:36.353244+00:00
-- url     : https://prove2.me/theorems/2739d6dc-5947-5b30-820d-4a407d4e49f7
-- title:
--   Integrable Triple Fubini
-- statement:
--   Integrable Triple Fubini. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.integrableTripleFubini {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (κ : Measure C) [SFinite μ] [SFinite ν] [SFinite κ]
    (f : A×B×C → ℝ) (hf : Integrable f (μ.prod (ν.prod κ))) :
    Integrable (fun z : A×B => ∫ c,f (z.1,z.2,c) ∂κ) (μ.prod ν) ∧
    (∫ z,f z ∂μ.prod (ν.prod κ)) = ∫ b,(∫ a,(∫ c,f (a,b,c) ∂κ) ∂μ) ∂ν := by sorry
