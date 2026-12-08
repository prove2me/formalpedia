-- Prove2me | Theorems.hex_47.hex_1f.Thm_Prove2MeQStirlingNormality_four_normal_limits
-- name    : Prove2MeQStirlingNormality.four_normal_limits
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:55:42.251936+00:00
-- url     : https://prove2.me/theorems/471fea6a-6ba4-53ee-a10e-ca5fe9977f47
-- title:
--   Normal limit for each of the four q-Stirling families
-- statement:
--   For arbitrary sequences of indices n and k tending to infinity with k ≤ n and k/n tending to α strictly between zero and one, every one of the four Stirling coefficient distributions, centered at its own mean and scaled by its own standard deviation, has CDF converging at every real x to the standard Gaussian CDF. [Original source](https://users.math.msu.edu/users/bsagan/Papers/Old/qStB-pub.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/sagan-swanson-normality/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/sagan-swanson-normality/LOCAL-LIMIT-AUDIT.md)
-- source:
--   Bruce Sagan and Joshua Swanson, q-Stirling numbers in type B, Conjecture 7.8, pp. 31–32, https://users.math.msu.edu/users/bsagan/Papers/Old/qStB-pub.pdf

import Definitions.hex_9b.hex_b9.Def_Prove2MeQStirlingNormality

open Prove2MeQStirlingNormality

open scoped BigOperators

theorem Prove2MeQStirlingNormality.four_normal_limits (N K : ℕ → ℕ) (hle : ∀ j, K j ≤ N j)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    (hK : Filter.Tendsto K Filter.atTop Filter.atTop)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (hr : Filter.Tendsto (fun j => (K j : ℝ)/(N j : ℝ)) Filter.atTop (nhds α))
    (family : Fin 4) (x : ℝ) :
    Filter.Tendsto (fun j => standardizedCDF (stirling family (N j) (K j)) x)
      Filter.atTop (nhds ((ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal)) := by sorry
