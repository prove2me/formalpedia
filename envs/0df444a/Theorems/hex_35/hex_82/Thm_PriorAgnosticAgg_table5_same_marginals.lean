-- Prove2me | Theorems.hex_35.hex_82.Thm_PriorAgnosticAgg_table5_same_marginals
-- name    : PriorAgnosticAgg.table5_same_marginals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:16:27.879388+00:00
-- url     : https://prove2.me/theorems/35825cfd-b135-5c87-8ed4-f67b542dab88
-- title:
--   Eqn. (9): the two Table 5 structures have identical marginal forecast distributions
-- statement:
--   Let $r=\sqrt5$. Consider the two single-expert information structures of Table 5 used in the proof of Theorem 5.1. In each, write $\lambda=\Pr[\theta=\theta_2]$ and $u=\Pr[s_H\mid\theta_1]$, $v=\Pr[s_H\mid\theta_2]$.
--   1. $\pi_A$: $\Theta_A=\{\tfrac{3-r}{4},1\}$ with $\lambda=\tfrac{3-r}{2}$, $u=\tfrac{3-r}{4}$ and $v=1$.
--   2. $\pi_B$: $\Theta_B=\{0,\tfrac{1+r}{4}\}$ with $\lambda=\tfrac{r-1}{2}$, $u=0$ and $v=\tfrac{1+r}{4}$.
--
--   In both structures:
--   1. the high signal has marginal probability $\Pr[s_H]=(1-\lambda)u+\lambda v=\tfrac12$;
--   2. the reports are $x_H=\mathbb E[\theta\mid s_H]=\tfrac{1+\sqrt5}{4}$ and $x_L=\mathbb E[\theta\mid s_L]=\tfrac{3-\sqrt5}{4}$;
--   3. the prior mean is $\mu=\tfrac12$.
--
--   Hence each expert's marginal forecast distribution is the same two-point law $\Pr[x_L]=\Pr[x_H]=\tfrac12$ under both structures (Eqn. (9)). An aggregator who knows the marginal forecast distributions therefore cannot tell the two structures apart. This is the indistinguishability on which the Theorem 5.1 lower bound rests.
--
--   **Formalization Note** A report $\mathbb E[\theta\mid s]$ is written as the weighted average `wavg` of the two states with weights $(1-\lambda)\Pr[s\mid\theta_1]$ and $\lambda\Pr[s\mid\theta_2]$.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 5.1, Table 5 and Eqn. (9), pp. 21-22

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem table5_same_marginals :
    let r := Real.sqrt 5
    -- structure A: Θ_A = {(3-√5)/4, 1}, Pr[θ = 1] = (3-√5)/2, Pr[s_H | θ₁] = (3-√5)/4, Pr[s_H | θ₂] = 1
    (1 - (3 - r) / 2) * ((3 - r) / 4) + (3 - r) / 2 * 1 = 1 / 2 ∧
    wavg ((1 - (3 - r) / 2) * ((3 - r) / 4)) ((3 - r) / 2 * 1) ((3 - r) / 4) 1 = (1 + r) / 4 ∧
    wavg ((1 - (3 - r) / 2) * (1 - (3 - r) / 4)) ((3 - r) / 2 * (1 - 1)) ((3 - r) / 4) 1 = (3 - r) / 4 ∧
    -- structure B: Θ_B = {0, (1+√5)/4}, Pr[θ = θ₂] = (√5-1)/2, Pr[s_H | θ₁] = 0, Pr[s_H | θ₂] = (1+√5)/4
    (1 - (r - 1) / 2) * 0 + (r - 1) / 2 * ((1 + r) / 4) = 1 / 2 ∧
    wavg ((1 - (r - 1) / 2) * 0) ((r - 1) / 2 * ((1 + r) / 4)) 0 ((1 + r) / 4) = (1 + r) / 4 ∧
    wavg ((1 - (r - 1) / 2) * (1 - 0)) ((r - 1) / 2 * (1 - (1 + r) / 4)) 0 ((1 + r) / 4) = (3 - r) / 4 ∧
    -- prior means
    (1 - (3 - r) / 2) * ((3 - r) / 4) + (3 - r) / 2 * 1 = 1 / 2 ∧
    (1 - (r - 1) / 2) * 0 + (r - 1) / 2 * ((1 + r) / 4) = 1 / 2 := by sorry
end PriorAgnosticAgg
