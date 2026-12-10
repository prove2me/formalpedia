-- Prove2me | Theorems.hex_2c.hex_a2.Thm_Mata2024_Bridges_discountedGeometricEnvelope
-- name    : Mata2024.Bridges.discountedGeometricEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:25:53.385304+00:00
-- url     : https://prove2.me/theorems/2ca2847e-2e8c-5f63-8bb1-0ea7817f61b1
-- title:
--   Integrability of the discounted segment envelope
-- statement:
--   A uniform bound on discounted segment costs and geometric expected discount give a finite expected total by Tonelli.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.discountedGeometricEnvelope {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (w B : ℕ → Ω → ℝ≥0∞) (ρ C : ℝ≥0∞) (hρ : ρ < 1) (hC : C < ⊤)
    (hmw : ∀ n, Measurable (w n)) (hmB : ∀ n, Measurable (B n))
    (hw : ∀ n, (∫⁻ ω, w n ω ∂P) ≤ ρ^n)
    (hB : ∀ n, (∫⁻ ω, w n ω * B n ω ∂P) ≤ C*(∫⁻ ω,w n ω ∂P)) :
    (∫⁻ ω, ∑' n, w n ω*B n ω ∂P) < ⊤ := by sorry
