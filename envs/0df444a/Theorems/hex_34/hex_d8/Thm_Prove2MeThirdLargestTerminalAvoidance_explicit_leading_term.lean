-- Prove2me | Theorems.hex_34.hex_d8.Thm_Prove2MeThirdLargestTerminalAvoidance_explicit_leading_term
-- name    : Prove2MeThirdLargestTerminalAvoidance.explicit_leading_term
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:07.092081+00:00
-- url     : https://prove2.me/theorems/34d8390d-1128-53b0-b6a0-944648018309
-- title:
--   Exact leading term for the original length-five conjecture
-- statement:
--   The number of length-n permutations avoiding 12345, 12354, 13452 and 23451 is asymptotic to (9√3/(16π))·9ⁿ/n³. [Original source](https://arxiv.org/html/2103.06918v2#S6.SS2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-third-largest-terminal/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-third-largest-terminal/AUDIT.md)
-- source:
--   Bóna and Pantone, Permutations avoiding sets of patterns with long monotone subsequences, Conjecture 6.2, https://arxiv.org/html/2103.06918v2#S6.SS2

import Definitions.hex_8f.hex_e8.Def_Prove2MeThirdLargestTerminalAvoidance

open Prove2MeThirdLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeThirdLargestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 3 : ℝ) /
      scale (9*Real.sqrt 3/(16*Real.pi)) 9 3 n) Filter.atTop (nhds 1) := by sorry
