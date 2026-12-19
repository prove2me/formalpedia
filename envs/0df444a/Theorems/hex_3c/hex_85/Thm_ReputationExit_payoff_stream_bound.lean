-- Prove2me | Theorems.hex_3c.hex_85.Thm_ReputationExit_payoff_stream_bound
-- name    : ReputationExit.payoff_stream_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:21:33.1565+00:00
-- url     : https://prove2.me/theorems/3c853f34-6492-500c-99e7-c825c3f23145
-- title:
--   Payoff streams are at most $p/(1-p)$ when survival is at most $p$
-- statement:
--   This is the last step of the proof of Theorem 2: when every per-period survival probability is uniformly small, so is every payoff stream of the long-run player.
--
--   Let $0 \le p < 1$. Let $(f_t)_{t \ge 0}$ be per-period survival probabilities with $0 \le f_t \le p$ for every $t$, and let $(v_t)_{t \ge 0}$ be stage payoffs with $|v_t| \le 1$. Then the payoff stream
--   $$\sum_{t=0}^{\infty} v_t \prod_{s=0}^{t} f_s$$
--   converges, and
--   $$\left|\sum_{t=0}^{\infty} v_t \prod_{s=0}^{t} f_s\right| \le \frac{p}{1-p}.$$
--
--   In the converse direction of Theorem 2 ($\tfrac{1}{1+c^*} > \mu$), Chebyshev's inequality bounds every per-period survival probability by $p = \tau/\eta^2$. This lemma then bounds every payoff stream by $p/(1-p)$, which vanishes as $\tau \to 0$.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Appendix, proof of Theorem 2, p. 37: "any per-period survival probability is bounded by τ/η², and so any payoff stream is bounded by p/(1−p) with p ≤ τ/η²"

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem payoff_stream_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (f v : ℕ → ℝ)
    (hf : ∀ t, f t ∈ Icc 0 p) (hv : ∀ t, |v t| ≤ 1) :
    Summable (fun t => v t * ∏ s ∈ Finset.range (t + 1), f s) ∧
    |∑' t, v t * ∏ s ∈ Finset.range (t + 1), f s| ≤ p / (1 - p) := by sorry
