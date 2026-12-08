-- Prove2me | Theorems.hex_34.hex_23.Thm_Prove2MePrimeFactorFluctuations_quarter_root_gaussian
-- name    : Prove2MePrimeFactorFluctuations.quarter_root_gaussian
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:52:54.369429+00:00
-- url     : https://prove2.me/theorems/34230da1-3502-5456-888a-7bfd10e1dbf5
-- title:
--   Quarter-root fluctuations converge to a Gaussian
-- statement:
--   For each real t, when n is uniformly chosen from 1 through X, the probability that (g(n)−log log n)/(log log n)^(1/4) is at most t converges to the probability that a centered Gaussian of variance 1/√π is at most t. [Original source](https://users.renyi.hu/~p_erdos/1987-15.pdf#page=5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pomerance-sarkozy-fluctuations/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pomerance-sarkozy-fluctuations/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/PomeranceSarkozySourceFluctuations.lean)
-- source:
--   Erdős, Pomerance and Sárközy, On locally repeated values of certain arithmetic functions III, §3 after Theorem 3.2, https://users.renyi.hu/~p_erdos/1987-15.pdf#page=5

import Definitions.hex_93.hex_0b.Def_Prove2MePrimeFactorFluctuations

open Prove2MePrimeFactorFluctuations

open scoped BigOperators

theorem Prove2MePrimeFactorFluctuations.quarter_root_gaussian (t : ℝ) :
    Filter.Tendsto (fun X : ℕ => proportion X {n | quarterRoot n ≤ t})
      Filter.atTop (nhds (gaussianCDF t)) := by sorry
