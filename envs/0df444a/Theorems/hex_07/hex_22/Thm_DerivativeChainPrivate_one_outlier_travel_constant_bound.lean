-- Prove2me | Theorems.hex_07.hex_22.Thm_DerivativeChainPrivate_one_outlier_travel_constant_bound
-- name    : DerivativeChainPrivate.one_outlier_travel_constant_bound
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-29T04:10:33.286887+00:00
-- url     : https://prove2.me/theorems/0722205f-f337-5d11-a73d-643c7005e9f6
-- title:
--   Sharp One-Outlier-Off-A-Line Travel Constant $\frac{2\sqrt{157}}{11} < 2.279$
-- statement:
--   Let $n \ge 2$ and $K \ge 0$. If either $n \le 6$ or $K \le \frac{6}{11}$, then
--
--   $$
--   \min\!\left(\sqrt{n - 1},\; 2\sqrt{1 + K^2}\right) \;\le\; \frac{2\sqrt{157}}{11}.
--   $$
--
--   This combines the generic Schoenberg degree bound $\sqrt{n - 1}$ for $n \le 6$ with the vertical-variation height-budget bound $2\sqrt{1 + K_n^2}$ ($K_n < \frac{6}{11}$ for $n \ge 7$), yielding the sharp arbitrary-line one-outlier chain constant $\frac{2\sqrt{157}}{11} \approx 2.27818 < 2.279$.
-- source:
--   Derivative-Chain Research Continuation (2026-11-24), branch origin/codex/q2-unrestricted-push-20261125, continuation-20261124/one-outlier/RESULT.md Section 1 eqs. (1)--(3).

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem DerivativeChainPrivate.one_outlier_travel_constant_bound (n : ℕ) (hn : 2 ≤ n) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : n ≤ 6 ∨ K ≤ (6 : ℝ) / 11) :
    min (Real.sqrt ((n : ℝ) - 1)) (2 * Real.sqrt (1 + K ^ 2)) ≤
      2 * Real.sqrt 157 / 11 := by sorry
