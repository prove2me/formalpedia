-- Prove2me | Theorems.hex_33.hex_65.Thm_Kyprianou_Ch09_McKean_stoppedPathProductKernel
-- name    : Kyprianou.Ch09.McKean.stoppedPathProductKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:34:53.249619+00:00
-- url     : https://prove2.me/theorems/3365531e-2848-5f11-81f5-2594aaf30d84
-- title:
--   Independent stopped-state, future-path and auxiliary-clock kernel
-- statement:
--   Once a stopped state and future path have product law, nonnegative tests of the state, future and an independent auxiliary clock can be integrated over fresh independent future and clock variables at each state, with any measurable state weight.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Once the stopped-state/future-path product law is known, a nonnegative
test against an independent auxiliary horizon can be evaluated against
an independent future and clock conditional on the stopped state. -/

theorem Kyprianou.Ch09.McKean.stoppedPathProductKernel {Ω A S E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace S] [MeasurableSpace E] (μ : Measure Ω)
    (ρ : Measure S) [SFinite ρ] (ν : Measure E) [SFinite ν]
    (U : Ω → A) (Z : Ω → S) (hU : AEMeasurable U μ) (hZ : AEMeasurable Z μ)
    (hLaw : μ.map (fun ω => (U ω, Z ω)) = (μ.map U).prod ρ)
    (B : A → ℝ≥0∞) (hB : Measurable B) (H : (A × S) × E → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ ω, B (U ω) * (∫⁻ e, H ((U ω, Z ω), e) ∂ν) ∂μ) =
    ∫⁻ ω, B (U ω) * (∫⁻ z, ∫⁻ e, H ((U ω,z), e) ∂ν ∂ρ) ∂μ := by sorry
