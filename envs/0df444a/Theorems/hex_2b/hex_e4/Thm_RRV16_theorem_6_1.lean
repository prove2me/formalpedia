-- Prove2me | Theorems.hex_2b.hex_e4.Thm_RRV16_theorem_6_1
-- name    : RRV16.theorem_6_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T18:29:13.23287+00:00
-- url     : https://prove2.me/theorems/2be49fd9-31b6-50af-a761-6c39d5ae1351
-- title:
--   Theorem 6.1 — A lower bound for privacy odometers
-- statement:
--   For every sufficiently small fixed $\delta>0$, every family of valid odometers must incur an excess over randomized-response drift on some stopped schedules at arbitrarily large horizons. With $t$ entries of $1/n$ followed by zeros, that excess is at least $(c/n)\sqrt{t\log(\log(n)/\delta)}$ for some $c>0$ independent of the odometer family.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §6, Theorem 6.1, Equation (7) and the stopping schedules of Algorithm 4. https://arxiv.org/pdf/1605.08294

import Definitions.hex_43.hex_83.Def_RRV16_Interaction
import Definitions.hex_58.hex_5f.Def_RRV16_Bounds

namespace RRV16

theorem theorem_6_1 :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ O : ℕ → List ℝ → WithTop ℝ,
        (∀ n, IsOdometer n δ (O n)) →
        ∀ N : ℕ, ∃ n ≥ max N 3, ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧
          ((t * rrDrift (1 / (n : ℝ)) +
            (c / n) * Real.sqrt (t * Real.log (Real.log n / δ)) : ℝ) : WithTop ℝ) ≤
            O n (stoppedSchedule n t) := by sorry

end RRV16
