-- Prove2me | Theorems.hex_44.hex_5f.Thm_PriorAgnosticAgg_binRegret_simple_avg_instance
-- name    : PriorAgnosticAgg.binRegret_simple_avg_instance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:20:24.371303+00:00
-- url     : https://prove2.me/theorems/445f31dd-db61-5a0c-b93e-7222c4080349
-- title:
--   Simple averaging reaches regret $1/16$ (Table 2)
-- statement:
--   Take $\Theta=\{0,1\}$ with uniform prior $\lambda=\tfrac12$. Expert 1's binary signal reveals the state: $\Pr[s_1=1\mid 0]=0$ and $\Pr[s_1=1\mid 1]=1$. Expert 2's signal is uninformative: $\Pr[s_2=1\mid\theta]=\tfrac12$ for both states. The Simple Averaging aggregator $f(x_1,x_2)=\frac{x_1+x_2}{2}$ then has regret
--   $$L(f\mid\Theta,\pi)=\frac1{16}=0.0625 .$$
--
--   Indeed, expert 1 reports $x_1=\theta$ and expert 2 reports $x_2=\tfrac12$, while the omniscient forecast is $\theta$. The averaging error is therefore always $\pm\tfrac14$.
--
--   This conditionally independent instance attains the worst-case regret $0.0625$ of Simple Averaging listed in Table 2. Numerically, no binary conditionally independent structure gives a larger regret.
--
--   **Formalization Note** The regret is `binRegret` with $(\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)=(0,1,\tfrac12,0,1,\tfrac12,\tfrac12)$.
-- source:
--   arXiv:2604.24517v2, Table 2, p. 13 (Simple Averaging, worst-case regret 0.0625)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_simple_avg_instance :
    binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) 0 1 (1/2) 0 1 (1/2) (1/2) = 1 / 16 := by sorry
end PriorAgnosticAgg
