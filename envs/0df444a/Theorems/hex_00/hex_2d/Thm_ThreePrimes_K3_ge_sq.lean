-- Prove2me | Theorems.hex_00.hex_2d.Thm_ThreePrimes_K3_ge_sq
-- name    : ThreePrimes.K3_ge_sq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:04.145265+00:00
-- url     : https://prove2.me/theorems/002d01d3-adf7-54a7-b48c-ba85d7fbd12f
-- title:
--   K₃(N) ≥ N²/16
-- statement:
--   For $N \ge 8$, $K_3(N) = \#\{(a, b, c) \in [1, N]^3 : a + b + c = N\} \ge N^2/16$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Conditional.lean#L294-L304

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.K3_ge_sq (N : ℕ) (hN : 8 ≤ N) : (N : ℝ) ^ 2 / 16 ≤ K3 N := by sorry
