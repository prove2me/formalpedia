-- Prove2me | Theorems.hex_0a.hex_cf.Thm_PriorAgnosticAgg_binRegret_yao_31_1326
-- name    : PriorAgnosticAgg.binRegret_yao_31_1326
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:59:22.590039+00:00
-- url     : https://prove2.me/theorems/0acf0599-4b17-5cbe-8108-c92af83e8a3b
-- title:
--   Averaged adversary of Theorem 3.4: mean regret $\ge 31/1326$
-- statement:
--   **The averaged adversary of Theorem 3.4.**
--
--   Consider the two binary-signal structures of Table 3. In both, the prior is uniform and the two experts' signals $s\in\{s_L,s_H\}$ are conditionally independent.
--   1. $\pi_A$: the states are $\Theta_A=\{0,\tfrac56\}$, with $\Pr[s_H\mid 0]=0$ and $\Pr[s_H\mid\tfrac56]=\tfrac34$. The low signal is noisy and the high signal is revealing.
--   2. $\pi_B$: the states are $\Theta_B=\{\tfrac16,1\}$, with $\Pr[s_H\mid\tfrac16]=\tfrac14$ and $\Pr[s_H\mid 1]=1$. The low signal is revealing and the high signal is noisy.
--
--   In both structures the experts report $x_L=\tfrac16$ or $x_H=\tfrac56$. For every aggregation function $f:[0,1]^2\to\mathbb R$,
--   $$\frac12\Big(L(f\mid\Theta_A,\pi_A\circ\pi_A)+L(f\mid\Theta_B,\pi_B\circ\pi_B)\Big)\ \ge\ \frac{31}{1326}\approx 0.023379 .$$
--
--   This is the computation at the heart of the proof of Theorem 3.4. The adversary mixes the two structures uniformly. The best response to the mixture is $f^*(x_L,x_L)=\tfrac{7}{78}$, $f^*(x_H,x_H)=\tfrac{71}{78}$ and $f^*(x_L,x_H)=f^*(x_H,x_L)=\tfrac12$, and it attains exactly $\tfrac{31}{1326}$. By Yao's principle, no aggregator can guarantee worst-case regret below $\tfrac{31}{1326}$ on conditionally independent structures.
--
--   **Formalization Note** Each regret is the platform function `binRegret`: $(\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)=(0,\tfrac56,\tfrac12,0,\tfrac34,0,\tfrac34)$ for $\pi_A$, and $(\tfrac16,1,\tfrac12,\tfrac14,1,\tfrac14,1)$ for $\pi_B$, where $u_i=\Pr[s_H\mid\theta_1]$ and $v_i=\Pr[s_H\mid\theta_2]$.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 3.4 and Table 3, pp. 13-15

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_yao_31_1326 (f : ℝ → ℝ → ℝ) :
    31 / 1326 ≤ (binRegret f 0 (5/6) (1/2) 0 (3/4) 0 (3/4) +
      binRegret f (1/6) 1 (1/2) (1/4) 1 (1/4) 1) / 2 := by sorry
end PriorAgnosticAgg
