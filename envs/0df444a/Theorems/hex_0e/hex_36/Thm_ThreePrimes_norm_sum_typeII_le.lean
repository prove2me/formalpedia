-- Prove2me | Theorems.hex_0e.hex_36.Thm_ThreePrimes_norm_sum_typeII_le
-- name    : ThreePrimes.norm_sum_typeII_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:26.028414+00:00
-- url     : https://prove2.me/theorems/0e36ccc2-0b3c-5b4f-ba22-2aa3afb81da4
-- title:
--   The type II term μ_{>U} * Λ_{>V} * 1
-- statement:
--   Here $e(x) = e^{2\pi i x}$, $\|x\|$ is the distance from $x$ to the nearest integer (`distInt`), and $\alpha$ is close to a reduced fraction: $(a, q) = 1$, $q \ge 2$ and $|\alpha - a/q| \le 1/q^2$. Here $f_{\le U}$ and $f_{>U}$ are $f$ restricted to $n \le U$ and to $n > U$ (`low`, `high`), $*$ is Dirichlet convolution and $\mathbf 1$ the constant function. For $U, V \ge 1$, with $W_{II}$ as in `WII`,
--   $$\Big|\sum_{1 \le n \le N} (\mu_{>U} * \Lambda_{>V} * \mathbf 1)(n)\, e(n\alpha)\Big| \le (\lfloor\log_2 N\rfloor + 1)\log N\sqrt{N\,W_{II}(q, N, U, V)}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Vinogradov.lean#L310-L427

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.norm_sum_typeII_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) :
    ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)‖ ≤
      (Nat.log 2 N + 1) * (Real.log N * √(N * WII q N U V)) := by sorry
