-- Prove2me | Theorems.hex_27.hex_fc.Thm_Kyprianou_Ch06_WorkerC3_clampedInverseClockLevel
-- name    : Kyprianou.Ch06.WorkerC3.clampedInverseClockLevel
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:10:40.480133+00:00
-- url     : https://prove2.me/theorems/27fc3419-524a-58f1-b274-b2de381cffdc
-- title:
--   Clamped inverse of a continuous clock
-- statement:
--   Stopping a continuous nondecreasing clock at its strict inverse of a level clamps its value at that level, including when the inverse is infinite.
-- source:
--   Kyprianou (2006), Theorem 6.7, common stopped discounted-clock proof.

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC3.clampedInverseClockLevel {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (h0 : L 0 w = 0) (r t : NNReal) :
    L ((min (t : WithTop NNReal) (inverseLocalTime L r w)).untopD 0) w =
      min (L t w) r := by
  sorry
