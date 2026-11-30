-- Prove2me | Theorems.hex_26.hex_ab.Thm_Kyprianou_Ch06_WorkerC3_meshL1Eventually
-- name    : Kyprianou.Ch06.WorkerC3.meshL1Eventually
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T04:57:44.475408+00:00
-- url     : https://prove2.me/theorems/26ab6d52-33d1-52c3-8dfa-5e430465c24d
-- title:
--   Uniform mesh mean square error yields eventual L1 accuracy
-- statement:
--   Under the stated integrability, domination and convergence conditions, a uniform square-error bound of epsilon squared over sixteen gives eventual L1 error less than epsilon.
-- source:
--   Kyprianou (2006), Chapter 6, Theorems 6.7 and 6.8, common mesh uniqueness argument.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.meshL1Eventually {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y B : Ω → ℝ) (f Z : ℕ → Ω → ℝ)
    (hY : Integrable Y P) (hB : Integrable B P)
    (hf : ∀ k, Integrable (f k) P) (hZ : ∀ k, Measurable (Z k))
    (hbound : ∀ k, ∀ᵐ w ∂P, |Z k w| ≤ B w)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun k => Z k w) atTop (𝓝 (Y w)))
    (hsq : ∀ k, Integrable (fun w => (f k w-Z k w)^2) P)
    (ε : ℝ) (he : 0 < ε)
    (hvar : ∀ k, (∫ w, (f k w-Z k w)^2 ∂P) ≤ ε^2/16) :
    ∀ᶠ k in atTop, (∫ w, |f k w-Y w| ∂P) < ε := by
  sorry
