-- Prove2me | Theorems.hex_0f.hex_6f.Thm_CryptoMiningMFG_reward_history_clock_thresholds
-- name    : CryptoMiningMFG.reward_history_clock_thresholds
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:46:03.297941+00:00
-- url     : https://prove2.me/theorems/0f6f8921-c057-5735-9106-76422d10d5c3
-- title:
--   Recovering reward counts and integrated intensities from past-dependent clock thresholds
-- statement:
--   For an arbitrary mining control against a constant positive mean rate, encode the remaining available hazard before each fresh clock by a nonnegative measurable function of the preceding clock values. Almost surely, cumulative used hazards never exceed the network intensity bound times the horizon, and eventually the number of hit thresholds and the sum of the used hazards give the terminal reward count and the time integral of realized reward intensity.
-- source:
--   Supporting lemma for the clock model of Li, Reppen and Sircar, A Mean Field Games Model for Cryptocurrency Mining, https://arxiv.org/abs/1912.01952v2, equations (2.2)–(2.3) and Proposition 3.1.

import Mathlib
import Definitions.hex_4f.hex_fb.Def_CryptoMiningMFG_RewardProcess

open MeasureTheory ProbabilityTheory Set CryptoMiningMFG
open scoped ENNReal

theorem CryptoMiningMFG.reward_history_clock_thresholds (P : Model)
    (b : ℝ) (_hb : 0 < b) (t : ℝ) (_ht : t ∈ Icc P.t0 P.T) (u : Control) :
    ∃ h : (j : ℕ) → (Fin j → ℝ) → ℝ, (∀ j, Measurable (h j)) ∧
      (∀ j p, 0 ≤ h j p) ∧ ∀ᵐ E : ℕ → ℝ ∂clockLaw,
        (∀ N, (∑ j ∈ Finset.range N, min (E j) (h j (fun i => E i.val))) ≤ P.K * (P.T-t)) ∧
        ∀ᶠ N : ℕ in Filter.atTop,
          (∑ j ∈ Finset.range N, (if E j ≤ h j (fun i => E i.val) then 1 else 0 : ℕ)) =
            (u.rewardCount P (fun _ => b) t E P.T).toNat ∧
          (∑ j ∈ Finset.range N, min (E j) (h j (fun i => E i.val))) =
            (∫⁻ s in Ioc t P.T, ENNReal.ofReal
              (P.K * u.rateAt P (fun _ => b) t E s /
                (u.rateAt P (fun _ => b) t E s + P.M * b))).toReal := by sorry
