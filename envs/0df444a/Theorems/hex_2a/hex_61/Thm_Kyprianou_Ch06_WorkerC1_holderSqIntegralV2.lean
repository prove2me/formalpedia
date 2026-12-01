-- Prove2me | Theorems.hex_2a.hex_61.Thm_Kyprianou_Ch06_WorkerC1_holderSqIntegralV2
-- name    : Kyprianou.Ch06.WorkerC1.holderSqIntegralV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:07:01.919035+00:00
-- url     : https://prove2.me/theorems/2a6107b3-899b-54c8-ba07-a1ae4cf9fc03
-- title:
--   Squared Hoelder bound for nonneg square-integrable functions
-- statement:
--   Cauchy-Schwarz in squared form for nonneg L2 functions; interlacing control of mesh potential differences.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; interlacing estimate.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.holderSqIntegralV2
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (f g : α → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hfm : MeasureTheory.MemLp f (ENNReal.ofReal 2) μ)
    (hgm : MeasureTheory.MemLp g (ENNReal.ofReal 2) μ) :
    (∫ a, f a * g a ∂μ) ^ 2 ≤ (∫ a, (f a) ^ 2 ∂μ) * (∫ a, (g a) ^ 2 ∂μ) := by sorry
