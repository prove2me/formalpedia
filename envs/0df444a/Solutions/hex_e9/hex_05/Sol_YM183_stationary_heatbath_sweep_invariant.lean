-- Prove2me | solution 1 for YM183.stationary_heatbath_sweep_invariant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:44:18.317301+00:00
-- url     : https://prove2.me/submissions/d9c5719c-8d67-461c-8e02-8068b476ca99

import Mathlib.Tactic

theorem solution
    (D a_int a_ext B d_prev d_next : Nat)
    (hD : 0 < D)
    (h_step : D * d_next ≤ a_ext * D + a_int * d_prev)
    (h_prev : d_prev ≤ B)
    (h_fp : a_ext * D + a_int * B ≤ D * B) :
    d_next ≤ B := by
  have h1 : a_int * d_prev ≤ a_int * B := Nat.mul_le_mul_left _ h_prev
  have : D * d_next ≤ D * B := by omega
  exact Nat.le_of_mul_le_mul_left this hD
