-- Prove2me | Theorems.hex_10.hex_ba.Thm_IdentifyControl_estimate_half
-- name    : IdentifyControl.estimate_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:42:50.885482+00:00
-- url     : https://prove2.me/theorems/10ba0e82-5418-5342-a550-7566155a1b8a
-- title:
--   Sharper final estimate for Theorem 6.2: $\ln(\ell(n+1))(k/\ell+m) \le (2+\delta) m\ln n$
-- statement:
--   For a natural number $n$ put $k = \lceil \log_2 n \rceil$ and $\ell = 2^k$. For every $\delta > 0$ there is $N \in \mathbb N$ such that for all $n \ge N$ and all integers $m \ge 1$,
--
--   $$
--   \ln\bigl(\ell\,(n+1)\bigr)\left(\frac{k}{\ell} + m\right) \le (2 + \delta)\, m \ln n .
--   $$
--
--   This sharpens the closing estimate of the proof of Theorem 6.2. The source bounds $k/\ell \le 1$, which costs a factor of about $(m+1)/m$ and forces $m^* > 5$. Since in fact $k/\ell \to 0$, the left-hand side is $(2 + o(1))\, m \ln n$ uniformly in $m \ge 1$. With $|X| = \ell(|U|+1)$ this means $\ln|X| \approx 2\ln|U|$, so a $c \ln|X|$-approximation for identifying sets yields a $(2c + o(1)) \ln|U|$-approximation for Set Cover.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, p. 19 (PDF 20), final display (sharpened: k/l -> 0 instead of k/l <= 1)

import Mathlib
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

namespace IdentifyControl
open SCX

theorem estimate_half (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 1 ≤ m →
      Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n + m) ≤ (2 + δ) * Real.log n * m := by sorry

end IdentifyControl
