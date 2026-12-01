-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.l2DiffBoundFromSecondMoments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:14:58.493794+00:00
-- url     : https://prove2.me/submissions/3095aefe-f5af-406d-beb7-4444495abe78

import Mathlib
open MeasureTheory
set_option autoImplicit false
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (X Y : Omega → Real)
    (hX : Integrable (fun w => (X w) ^ 2) P)
    (hY : Integrable (fun w => (Y w) ^ 2) P)
    (hXY : Integrable (fun w => (X w - Y w) ^ 2) P)
    (a b : Real) (ha : ∫ w, (X w) ^ 2 ∂P ≤ a)
    (hb : ∫ w, (Y w) ^ 2 ∂P ≤ b) :
    ∫ w, (X w - Y w) ^ 2 ∂P ≤ 2 * (a + b) := by
  have hp : ∀ w, (X w - Y w) ^ 2 ≤ 2 * ((X w) ^ 2 + (Y w) ^ 2) := by
    intro w; nlinarith [sq_nonneg (X w + Y w)]
  have hRHS : Integrable (fun w => 2 * ((X w) ^ 2 + (Y w) ^ 2)) P :=
    ((hX.add hY).const_mul 2)
  have hm : ∫ w, (X w - Y w) ^ 2 ∂P ≤
      ∫ w, 2 * ((X w) ^ 2 + (Y w) ^ 2) ∂P :=
    integral_mono_ae hXY hRHS (by filter_upwards with w; exact hp w)
  have heq : ∫ w, 2 * ((X w) ^ 2 + (Y w) ^ 2) ∂P =
      2 * (∫ w, (X w) ^ 2 ∂P + ∫ w, (Y w) ^ 2 ∂P) := by
    rw [integral_const_mul, integral_add hX hY]
  linarith [hm, heq, ha, hb]
