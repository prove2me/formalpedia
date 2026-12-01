-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.integralSqSubLeTwoAddSq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:03:37.823457+00:00
-- url     : https://prove2.me/submissions/2007e88a-7faf-4c9c-a2d9-c2c0dfcafa11

import Mathlib
open MeasureTheory
set_option autoImplicit false
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (V W : Omega → Real) (hV : Integrable (fun w => (V w) ^ 2) P) (hW : Integrable (fun w => (W w) ^ 2) P) (hVW : Integrable (fun w => (V w - W w) ^ 2) P) : ∫ w, (V w - W w) ^ 2 ∂P ≤ 2 * (∫ w, (V w) ^ 2 ∂P + ∫ w, (W w) ^ 2 ∂P) := by
  have hp : ∀ w, (V w - W w) ^ 2 ≤ 2 * ((V w) ^ 2 + (W w) ^ 2) := by
    intro w; nlinarith [sq_nonneg (V w + W w)]
  have hRHS : Integrable (fun w => 2 * ((V w) ^ 2 + (W w) ^ 2)) P := ((hV.add hW).const_mul 2)
  have hm : ∫ w, (V w - W w) ^ 2 ∂P ≤ ∫ w, 2 * ((V w) ^ 2 + (W w) ^ 2) ∂P := by
    exact integral_mono_ae hVW hRHS (by filter_upwards with w; exact hp w)
  rwa [integral_const_mul, integral_add hV hW] at hm
