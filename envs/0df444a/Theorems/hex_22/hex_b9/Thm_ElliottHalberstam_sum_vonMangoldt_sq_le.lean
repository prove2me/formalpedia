-- Prove2me | Theorems.hex_22.hex_b9.Thm_ElliottHalberstam_sum_vonMangoldt_sq_le
-- name    : ElliottHalberstam.sum_vonMangoldt_sq_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:53:53.004472+00:00
-- url     : https://prove2.me/theorems/22b97628-2c4e-5f58-b5b1-f8287f645368
-- title:
--   The sum of Λ(n)² up to x
-- statement:
--   For real $x \ge 1$,
--   $$\sum_{0 < n \le x} \Lambda(n)^2 \le 7\,x\log x.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L329-L347

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_vonMangoldt_sq_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ 7 * x * Real.log x := by sorry
