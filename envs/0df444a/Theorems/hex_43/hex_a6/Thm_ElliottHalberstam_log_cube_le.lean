-- Prove2me | Theorems.hex_43.hex_a6.Thm_ElliottHalberstam_log_cube_le
-- name    : ElliottHalberstam.log_cube_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:54:29.302844+00:00
-- url     : https://prove2.me/theorems/43a6b3ab-f5f8-518f-a1b7-805b9a0baeb0
-- title:
--   (log x)³ ≤ 27x
-- statement:
--   For every real $x \ge 0$, $(\log x)^3 \le 27x$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L384-L398

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.log_cube_le {x : ℝ} (hx : 0 ≤ x) : Real.log x ^ 3 ≤ 27 * x := by sorry
