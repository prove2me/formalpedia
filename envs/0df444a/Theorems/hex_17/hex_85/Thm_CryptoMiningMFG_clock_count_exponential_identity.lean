-- Prove2me | Theorems.hex_17.hex_85.Thm_CryptoMiningMFG_clock_count_exponential_identity
-- name    : CryptoMiningMFG.clock_count_exponential_identity
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:38:14.600669+00:00
-- url     : https://prove2.me/theorems/1785f569-1a94-5eea-8bcb-1e89b4141bb2
-- title:
--   Normalization of the compensated exponential of the mining reward count
-- statement:
--   For the controlled mining count N and realized reward intensity λ over [t,T], at any positive constant background rate and for every θ>0, the expectation of exp(−θN + (1−exp(−θ))∫λ ds) under the i.i.d. unit exponential clock law is one. This is an exponential compensation identity for the reward process, applicable to history-dependent controls.
-- source:
--   Derived probability lemma for the clock encoding of Li, Reppen and Sircar, A Mean Field Games Model for Cryptocurrency Mining, arXiv:1912.01952v2, eq. (2.2), pp. 8–9 and Proposition 3.1, pp. 14–15. https://arxiv.org/abs/1912.01952v2

import Mathlib
import Definitions.hex_4f.hex_fb.Def_CryptoMiningMFG_RewardProcess

open MeasureTheory
open scoped ENNReal

theorem CryptoMiningMFG.clock_count_exponential_identity (P : CryptoMiningMFG.Model)
    (b : ℝ) (_hb : 0 < b) (t : ℝ) (_ht : t ∈ Set.Icc P.t0 P.T)
    (u : CryptoMiningMFG.Control) (θ : ℝ) (_hθ : 0 < θ) :
    (∫⁻ E, ENNReal.ofReal (Real.exp
      (-θ * (((u.rewardCount P (fun _ => b) t E P.T).toNat : ℕ) : ℝ)
       + (1 - Real.exp (-θ)) *
         (∫⁻ s in Set.Ioc t P.T, ENNReal.ofReal
           (P.K * u.rateAt P (fun _ => b) t E s /
             (u.rateAt P (fun _ => b) t E s + P.M * b))).toReal))
      ∂CryptoMiningMFG.clockLaw) = 1 := by sorry
