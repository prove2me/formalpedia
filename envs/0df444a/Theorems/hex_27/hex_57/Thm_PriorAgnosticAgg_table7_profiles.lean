-- Prove2me | Theorems.hex_27.hex_57.Thm_PriorAgnosticAgg_table7_profiles
-- name    : PriorAgnosticAgg.table7_profiles
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:34:56.824918+00:00
-- url     : https://prove2.me/theorems/275747e7-8ef9-58ca-aa3d-5bc6b0fa6d25
-- title:
--   Table 7: constant reports, revealing omniscient forecast, regret at least 1/4
-- statement:
--   This collects the facts about the hard information structure of Table 7, used in the proof of Proposition 5.4.
--
--   Take the binary state space $\Theta=\{0,1\}$ with uniform prior $\lambda(0)=\lambda(1)=\tfrac12$. Each expert receives a binary signal $s_i\in\{s_L,s_H\}$. Given $\theta=0$, the pair $(s_1,s_2)$ is $(s_L,s_L)$ or $(s_H,s_H)$ with probability $\tfrac12$ each. Given $\theta=1$, it is $(s_L,s_H)$ or $(s_H,s_L)$ with probability $\tfrac12$ each. Thus the joint probability of $(\theta,s_1,s_2)$ is
--   $$P(\theta,s_1,s_2)=\begin{cases}\tfrac14 & \text{if } \theta=1 \text{ exactly when } s_1\ne s_2,\\ 0&\text{otherwise.}\end{cases}$$
--   Under this structure:
--   1. every signal profile $(s_1,s_2)$ has unconditional probability $\tfrac14$;
--   2. expert 1's report satisfies $x_1(s_L)=x_1(s_H)=\mathbb E[\theta\mid s_1]=\tfrac12$;
--   3. expert 2's report satisfies $x_2(s_L)=x_2(s_H)=\tfrac12$;
--   4. the omniscient forecast $\mathbb E[\theta\mid s_1,s_2]$ equals $0$ on concordant profiles and $1$ on discordant profiles;
--   5. for every constant $c\in\mathbb R$,
--   $$\sum_{s_1,s_2}\Pr[s_1,s_2]\,\big(c-\mathbb E[\theta\mid s_1,s_2]\big)^2\ \ge\ \tfrac14 .$$
--
--   Since both reports are the constant $\tfrac12$, any aggregator outputs the single value $c=f(\tfrac12,\tfrac12)$. By item 5 its regret is at least $\tfrac14$, even though each expert's marginal forecast distribution (a point mass at $\tfrac12$) is known. This is the lower bound of Proposition 5.4.
--
--   **Formalization Note** States and signals are encoded as `Bool` (`true` is $\theta=1$, resp. $s_H$). The joint law is passed as a function `table7Joint` together with the hypothesis fixing it to the table above. Conditional expectations are written as ratios of sums of joint probabilities.
-- source:
--   arXiv:2604.24517v2, proof of Proposition 5.4, Table 7, p. 24

import Mathlib

namespace PriorAgnosticAgg
theorem table7_profiles (table7Joint : Bool → Bool → Bool → ℝ)
    (hP : table7Joint = fun θ s₁ s₂ => if xor s₁ s₂ = θ then 1 / 4 else 0) :
    (∀ s₁ s₂ : Bool, table7Joint false s₁ s₂ + table7Joint true s₁ s₂ = 1 / 4) ∧
    (∀ s₁ : Bool, (∑ s₂ : Bool, table7Joint true s₁ s₂) / (∑ θ : Bool, ∑ s₂ : Bool, table7Joint θ s₁ s₂)
        = 1 / 2) ∧
    (∀ s₂ : Bool, (∑ s₁ : Bool, table7Joint true s₁ s₂) / (∑ θ : Bool, ∑ s₁ : Bool, table7Joint θ s₁ s₂)
        = 1 / 2) ∧
    (∀ s₁ s₂ : Bool, table7Joint true s₁ s₂ / (table7Joint false s₁ s₂ + table7Joint true s₁ s₂)
        = if xor s₁ s₂ then 1 else 0) ∧
    (∀ c : ℝ, 1 / 4 ≤ ∑ s₁ : Bool, ∑ s₂ : Bool, (table7Joint false s₁ s₂ + table7Joint true s₁ s₂) *
        (c - table7Joint true s₁ s₂ / (table7Joint false s₁ s₂ + table7Joint true s₁ s₂)) ^ 2) := by sorry
end PriorAgnosticAgg
