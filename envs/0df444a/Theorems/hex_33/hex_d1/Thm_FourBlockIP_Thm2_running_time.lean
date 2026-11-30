-- Prove2me | Theorems.hex_33.hex_d1.Thm_FourBlockIP_Thm2_running_time
-- name    : FourBlockIP.Thm2.running_time
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:46:45.935052+00:00
-- url     : https://prove2.me/theorems/33d194cc-b295-5e75-a550-def767680cb4
-- title:
--   Running-time calculation in the proof of Theorem 2 (Koutecký–Lassota–Ligthart)
-- statement:
--   Let $c,c_0,c_1,c_2$ be constants. Here $c$ is the constant of the framework running time (Theorem 3), $c_0$ is the exponent in the bound $M\le2^{(c_0(r+s)\Delta)^{r(r+s)}}$ on the number of candidate points (Proposition 10), $c_1$ is the exponent of the $n$-fold IP algorithm, and $c_2$ is the constant of matrix–vector multiplication. Then there is a constant $c'\ge2$ with the following property.
--
--   Let $I$ be a 4-block instance with block dimensions $r,s,t,n,p$, coefficient bound $\Delta$ and box $[l,u]$. Write $\bar r=\max(r,1)$, $\bar s=\max(s,1)$, $\bar\Delta=\max(\Delta,1)$, $\bar p=\max(p,1)$ and $N=\max(t,1)\max(n,1)$. Assume:
--
--   1. $1\le M\le2^{(c_0(\bar r+s)\bar\Delta)^{\bar r(\bar r+s)}}$;
--   2. the $n$-fold IP oracle on an instance of encoding size $\sigma$ takes time
--   $$T_{\mathrm{opt}}(\sigma)\le(\bar r\bar s\bar\Delta+1)^{c_1\bar r\bar s(\bar r+s)}(N+r+ns)\log(N+r+ns+2)\log(\sigma+2);$$
--   3. matrix–vector multiplication takes time $T_{\mathrm{mul}}\le c_2(r+s+1)N$.
--
--   Then the running-time bound of the framework (Theorem 3), instantiated as in the proof of Theorem 2, satisfies
--
--   $$c\,M^p\,2^{cp^2\log(p+2)}\Big(\log(\rho+2)^c+\log(\rho+2)\big(T_{\mathrm{opt}}((1+2\Delta tn)w)+T_{\mathrm{mul}}+m+\ell\big)\Big)\le 2^{(c'(\bar r+s)\bar\Delta)^{\bar r(\bar r+s)}\bar p+c'\bar p^2\log(\bar p+2)}\,c'\,N\,\log(N+2)^{c'}\,\log(\|u-l\|_\infty+2)^{c'}.$$
--
--   The framework is instantiated with $m=r+ns$ constraints, $\ell=2p$ inequalities, local box width $w=\|u_x-l_x\|_\infty$, $U=\Delta tn$ and radius $\rho=\|u_y-l_y\|_\infty/2+1$.
--
--   The right-hand side is the running time $2^{O(1)\cdot((r+s)\Delta)^{r(r+s)}p+O(p^2\log p)}\cdot tn\cdot\log(tn)^{O(1)}\log(\|u-l\|_\infty)^{O(1)}$ claimed in Theorem 2. This is the arithmetic step that turns the framework bound into the FPT running time.
--
--   **Formalization Note** Logarithms are base-2 natural-number logarithms of the argument plus 2, except $\log_2(\rho+2)$, which is real (`Real.logb`), as in `frameworkBound`. Parameters are padded by $\max(\cdot,1)$ as in `goalBound`, and `fwl`, `fwu`, `fwRho` are the framework-instance data of the proof of Theorem 2.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 9, proof of Theorem 2, displayed running-time computation

import Mathlib
import Definitions.hex_a7.hex_67.Def_FourBlockIP_FPT_Framework
import Definitions.hex_b1.hex_98.Def_FourBlockIP_Thm2_FrameworkInstance

namespace FourBlockIP.Thm2
open FourBlockIP.FPT

theorem running_time (c c0 c1 c2 : ℕ) : ∃ c' : ℕ, 2 ≤ c' ∧ ∀ (I : Instance) (M Tmul : ℕ) (Topt : ℕ → ℕ),
    1 ≤ M → M ≤ 2 ^ ((c0 * (max I.r 1 + I.s) * max I.delta 1) ^ (max I.r 1 * (max I.r 1 + I.s))) →
    (∀ σ, Topt σ ≤ (max I.r 1 * max I.s 1 * max I.delta 1 + 1) ^ (c1 * (max I.r 1 * max I.s 1 * (max I.r 1 + I.s))) * (max I.t 1 * max I.n 1 + I.r + I.n * I.s) * Nat.log 2 (max I.t 1 * max I.n 1 + I.r + I.n * I.s + 2) * Nat.log 2 (σ + 2)) →
    Tmul ≤ c2 * (I.r + I.s + 1) * (max I.t 1 * max I.n 1) →
    frameworkBound c I.p M (I.delta * I.t * I.n) Topt Tmul (I.r + I.n * I.s) (I.p + I.p) (domainLength (fwl I) (fwu I)) (fwRho I) ≤ (goalBound c' I : ℝ) := by
  sorry

end FourBlockIP.Thm2
