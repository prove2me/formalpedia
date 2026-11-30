-- Prove2me | Theorems.hex_0a.hex_1d.Thm_RecoveryStorage3SUM_FN_fn_param_bounds
-- name    : RecoveryStorage3SUM.FN.fn_param_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:18.760524+00:00
-- url     : https://prove2.me/theorems/0a1d114e-368f-4f5f-b332-d19e3a28ee12
-- title:
--   Parameter bounds for the rainbow-table inverter
-- statement:
--   Fix $D\ge1$. There is a constant $K>0$ with the following property. Let $1\le T\le N$, let $f:[N]\to[N]$, let $q(f)$ be its collision probability, and set
--
--   $$S_0=\log^2(N+2)\,\sqrt{N^3q(f)/T}.$$
--
--   The parameters $(P,Q,\lambda,M_0,t,m,\ell)$ of the inverter `RecoveryStorage3SUM_FN` then satisfy the following.
--
--   1. $P$ is prime, $N\le P\le 2N$, and $P\le Q\le P^2$.
--   2. In the rainbow regime:
--      - $m,t,\ell\ge1$;
--      - $mt\le P$ and $32mtQ\le P^2$;
--      - $8P\lambda\le \ell mt$;
--      - $\ell(m+t)\le K S_0$, $\ell t^2\le KT$, and $\ell mt\le K N\log(N+2)$.
--   3. Otherwise, $N\le K S_0$.
--
--   These are the arithmetic facts behind the time and space bounds of Lemma 2.3. Item 2 gives the stored space $\widetilde O(\sqrt{N^3q/T})$, query time $\widetilde O(T)$, and preprocessing $\widetilde O(N)$ of the rainbow tables. Item 3 says that a full inverse table fits within the space bound whenever the rainbow regime is not used.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.3 (Fiat–Naor), p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf ; Fiat–Naor, SIAM J. Comput. 29(3), 1999, https://doi.org/10.1137/S0097539795280512

import Mathlib
import Definitions.hex_53.hex_30.Def_RecoveryStorage3SUM_FN
import Definitions.hex_b6.hex_51.Def_RecoveryStorage3SUM_Adaptive_OracleMachine

set_option autoImplicit false

namespace RecoveryStorage3SUM.FN

open RecoveryStorage3SUM.Adaptive in
theorem fn_param_bounds (D : ℕ) (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
      let pr := params N T D f
      let S0 : ℝ := Real.log ((N : ℝ) + 2) ^ 2 *
        Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))
      N ≤ pr.P ∧ pr.P ≤ 2 * N ∧ pr.P.Prime ∧ pr.P ≤ pr.Q ∧ pr.Q ≤ pr.P ^ 2 ∧
      (rainbowRegime pr →
        1 ≤ pr.m ∧ 1 ≤ pr.t ∧ 1 ≤ pr.ell ∧ pr.m * pr.t ≤ pr.P ∧
        32 * (pr.m * pr.t) * pr.Q ≤ pr.P ^ 2 ∧ 8 * pr.P * pr.l ≤ pr.ell * (pr.m * pr.t) ∧
        ((pr.ell * (pr.m + pr.t) : ℕ) : ℝ) ≤ K * S0 ∧ ((pr.ell * pr.t * pr.t : ℕ) : ℝ) ≤ K * T ∧
        ((pr.ell * pr.m * pr.t : ℕ) : ℝ) ≤ K * Real.log ((N : ℝ) + 2) * N) ∧
      (¬ rainbowRegime pr → (N : ℝ) ≤ K * S0) := by sorry

end RecoveryStorage3SUM.FN
