-- Prove2me | Theorems.hex_1c.hex_d6.Thm_ThreePrimes_R_lower_of_PNT
-- name    : ThreePrimes.R_lower_of_PNT
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:59.495674+00:00
-- url     : https://prove2.me/theorems/1cd67faa-dd58-57bf-97ae-2123f929afcf
-- title:
--   PNT with error term implies R(N) ≫ N² for odd N
-- statement:
--   Assume $\mathrm{PNT}$ is the statement that for every $A > 0$ there is $C$ with $|\psi(x) - x| \le Cx/(\log x)^A$ for all $x > 2$ (`PNTStatement`). Then there are $c > 0$ and $N_0$ such that $R(N) = \sum_{a + b + c = N,\ a, b, c \ge 1} \Lambda(a)\Lambda(b)\Lambda(c)$ satisfies $R(N) \ge cN^2$ for every odd $N \ge N_0$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Conditional.lean#L412-L547

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.R_lower_of_PNT (hPNT : PNTStatement) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → c * (N : ℝ) ^ 2 ≤ R N := by sorry
