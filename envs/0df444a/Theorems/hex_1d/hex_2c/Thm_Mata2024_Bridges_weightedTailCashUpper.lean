-- Prove2me | Theorems.hex_1d.hex_2c.Thm_Mata2024_Bridges_weightedTailCashUpper
-- name    : Mata2024.Bridges.weightedTailCashUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.390628+00:00
-- url     : https://prove2.me/theorems/1d2c114b-614e-5c55-b71b-d7651aefc0de
-- title:
--   Weighted Tail Cash Upper
-- statement:
--   Weighted Tail Cash Upper. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.weightedTailCashUpper {A : Type} [MeasurableSpace A] (μ : Measure A)
    (w : A → ℝ) (hw : Measurable w) (h0 : ∀ a, 0 ≤ w a)
    (L R : A → ℝ≥0∞) (hL : Measurable L) (hR : Measurable R)
    (hl : (∫⁻ a, ENNReal.ofReal (w a)*L a ∂μ) < ⊤)
    (hr : (∫⁻ a, ENNReal.ofReal (w a)*R a ∂μ) < ⊤) (β : ℝ)
    (v : A → ℝ) (hv : Integrable (fun a => w a*v a) μ)
    (h : ∀ᵐ a ∂μ, (L a).toReal-β*(R a).toReal ≤ v a) :
    (∫⁻ a,ENNReal.ofReal (w a)*L a ∂μ).toReal-β*(∫⁻ a,ENNReal.ofReal (w a)*R a ∂μ).toReal ≤
      ∫ a,w a*v a ∂μ := by sorry
