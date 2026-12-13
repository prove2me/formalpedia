-- Prove2me | Theorems.hex_04.hex_0f.Thm_ThreePrimes_poleB_eq_LSeries
-- name    : ThreePrimes.poleB_eq_LSeries
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:16.005433+00:00
-- url     : https://prove2.me/theorems/040f8ffb-3369-5f04-8e50-89ad566b9b55
-- title:
--   −(ζ'/ζ)(s) − ζ(s) as a Dirichlet series
-- statement:
--   Let $G(s) = (s - 1)\zeta(s)$ and $B(s) = -G'(s)/G(s) - (G(s) - 1)/(s - 1)$ (`poleB`). For $\operatorname{Re} s > 1$,
--   $$B(s) = \sum_{n \ge 1} \frac{\Lambda(n) - 1}{n^s}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ZetaPole.lean#L91-L117

import Mathlib
import Definitions.hex_5c.hex_46.Def_TP_ThreePrimes_ZetaPole

open Complex Filter Topology LSeries
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes

theorem ThreePrimes.poleB_eq_LSeries {s : ℂ} (hs : 1 < s.re) : poleB s = LSeries vmSub s := by sorry
