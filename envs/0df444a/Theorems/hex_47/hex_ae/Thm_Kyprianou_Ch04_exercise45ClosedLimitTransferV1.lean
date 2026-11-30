-- Prove2me | Theorems.hex_47.hex_ae.Thm_Kyprianou_Ch04_exercise45ClosedLimitTransferV1
-- name    : Kyprianou.Ch04.exercise45ClosedLimitTransferV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:29:08.41262+00:00
-- url     : https://prove2.me/theorems/47ae0245-fd52-41a5-b308-b4bf3fef8e94
-- title:
--   Full positive-cutoff limit transfers to all left-limit selections
-- statement:
--   Full positive-cutoff limit transfers to all left-limit selections
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open Filter Set Topology
set_option autoImplicit false

/-- A full positive-cutoff limit also controls every left-limit selection near zero. -/
theorem Kyprianou.Ch04.exercise45ClosedLimitTransferV1 (F G : ℝ → ℝ) (z : ℝ)
    (hF : Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds z))
    (hG : ∀ a : ℝ, 0 < a → a < 1 →
      Tendsto F (nhdsWithin a (Iio a)) (nhds (G a))) :
    Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds z) := by
  sorry
