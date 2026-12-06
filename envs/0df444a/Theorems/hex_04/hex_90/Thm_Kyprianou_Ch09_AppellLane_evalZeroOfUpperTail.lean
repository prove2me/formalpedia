-- Prove2me | Theorems.hex_04.hex_90.Thm_Kyprianou_Ch09_AppellLane_evalZeroOfUpperTail
-- name    : Kyprianou.Ch09.AppellLane.evalZeroOfUpperTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:26:04.758312+00:00
-- url     : https://prove2.me/theorems/0490f61d-75f3-5927-aaa2-fe5af784299f
-- title:
--   Centred averaging function controlled by upper-tail integrals
-- statement:
--   Let Y be a nonnegative real random variable with positive probability in every neighbourhood of zero. If f is continuous, f(Y) has mean zero, and its integral over every positive upper cut is nonnegative, then f(0) is nonpositive.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal

/-- For a centred averaging function, nonnegative upper-tail integrals force
a nonpositive value at the origin if every positive neighbourhood of zero
has positive mass and the law is supported on the nonnegative half-line. -/

theorem Kyprianou.Ch09.AppellLane.evalZeroOfUpperTail {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (Y : S → ℝ) (f : ℝ → ℝ)
    (hY : AEMeasurable Y μ) (hY0 : ∀ᵐ s ∂μ, 0 ≤ Y s)
    (hsmall : ∀ a : ℝ, 0 < a → μ {s | Y s < a} ≠ 0)
    (hf : Continuous f) (hint : Integrable (fun s => f (Y s)) μ)
    (hmean : (∫ s, f (Y s) ∂μ) = 0)
    (hupper : ∀ a : ℝ, 0 < a →
      0 ≤ (∫ s, if a ≤ Y s then f (Y s) else 0 ∂μ)) :
    f 0 ≤ 0 := by sorry
