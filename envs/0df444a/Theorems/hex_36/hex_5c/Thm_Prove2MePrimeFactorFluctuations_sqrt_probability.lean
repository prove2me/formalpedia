-- Prove2me | Theorems.hex_36.hex_5c.Thm_Prove2MePrimeFactorFluctuations_sqrt_probability
-- name    : Prove2MePrimeFactorFluctuations.sqrt_probability
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:53:05.08524+00:00
-- url     : https://prove2.me/theorems/365cd818-6f64-5b32-819e-9956eedf229f
-- title:
--   Square-root fluctuations converge in probability to zero
-- statement:
--   For every positive real ε, the proportion of 1 ≤ n ≤ X with absolute square-root-normalized deviation greater than ε tends to zero. [Original source](https://users.renyi.hu/~p_erdos/1987-15.pdf#page=5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pomerance-sarkozy-fluctuations/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pomerance-sarkozy-fluctuations/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/PomeranceSarkozySourceFluctuations.lean)
-- source:
--   Erdős, Pomerance and Sárközy, On locally repeated values of certain arithmetic functions III, §3 after Theorem 3.2, https://users.renyi.hu/~p_erdos/1987-15.pdf#page=5

import Definitions.hex_93.hex_0b.Def_Prove2MePrimeFactorFluctuations

open Prove2MePrimeFactorFluctuations

open scoped BigOperators

theorem Prove2MePrimeFactorFluctuations.sqrt_probability (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ => proportion X {n | ε < |sqrtScaled n|})
      Filter.atTop (nhds 0) := by sorry
