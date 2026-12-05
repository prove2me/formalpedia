-- Prove2me | Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch08_StageB_contDiffOnIoiIffPrimitivePerturbationV1
-- name    : Kyprianou.Ch08.StageB.contDiffOnIoiIffPrimitivePerturbationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:41:13.146353+00:00
-- url     : https://prove2.me/theorems/3c2024ba-91f6-5676-99cf-2b6d9be96a82
-- title:
--   Primitive perturbation preserves finite regularity on the positive half-line
-- statement:
--   Adding a constant multiple of the primitive and multiplying by a nonzero constant preserves every finite differentiability order of a continuous positive-side function.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory intervalIntegral
open scoped ContDiff

theorem Kyprianou.Ch08.StageB.contDiffOnIoiIffPrimitivePerturbationV1 (F U : ℝ → ℝ) (d b : ℝ) (hd : d ≠ 0)
    (hFmeas : Measurable F)
    (hFI : ∀ x > 0, IntervalIntegrable F volume 0 x)
    (hFcont : ContinuousOn F (Ioi (0 : ℝ)))
    (hU : ∀ x > 0, U x = d * (F x + b * ∫ s in (0 : ℝ)..x, F s))
    (n : ℕ) :
    ContDiffOn ℝ n F (Ioi (0 : ℝ)) ↔
      ContDiffOn ℝ n U (Ioi (0 : ℝ)) := by sorry
