-- Prove2me | Theorems.hex_41.hex_ed.Thm_ThreePrimes_one_div_le_distInt
-- name    : ThreePrimes.one_div_le_distInt
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:52.524897+00:00
-- url     : https://prove2.me/theorems/41ed4fdd-2ae0-5ba5-8324-bb82767e8460
-- title:
--   A non-integer m/n is at least 1/n from the integers
-- statement:
--   If $n \ge 1$ and $n \nmid m$, then $\|m/n\| \ge 1/n$, where $\|\cdot\|$ is the distance to the nearest integer.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Arcs.lean#L67-L79

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes

theorem ThreePrimes.one_div_le_distInt {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : ¬ (n : ℤ) ∣ m) :
    1 / (n : ℝ) ≤ distInt ((m : ℝ) / n) := by sorry
