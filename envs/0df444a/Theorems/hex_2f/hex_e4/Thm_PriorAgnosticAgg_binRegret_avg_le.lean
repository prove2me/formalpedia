-- Prove2me | Theorems.hex_2f.hex_e4.Thm_PriorAgnosticAgg_binRegret_avg_le
-- name    : PriorAgnosticAgg.binRegret_avg_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:26:06.356921+00:00
-- url     : https://prove2.me/theorems/2fe488b0-8ef9-5507-bff9-c77c1d522a6e
-- title:
--   Simple averaging for every prior: $L\le(\theta_2-\theta_1)^2/16$
-- statement:
--   **Simple averaging loses at most $(\theta_2-\theta_1)^2/16$, for every prior.** Consider the binary-signal conditionally independent structures of the proof of Theorem 3.2. The state space is $\Theta=\{\theta_1,\theta_2\}$, the prior is $\Pr[\theta=\theta_2]=\lambda\in[0,1]$, and there are two experts with binary signals. Expert $i$ sees the signal `true` with probability $u_i$ in state $\theta_1$ and $v_i$ in state $\theta_2$, and reports $x_i=\mathbb E[\theta\mid s_i]$. Let $L(f)$ be the expected squared distance between $f(x_1,x_2)$ and the omniscient forecast $\mathbb E[\theta\mid s_1,s_2]$. Then, for every $\lambda\in[0,1]$ and all $u_1,v_1,u_2,v_2\in[0,1]$,
--   $$L\Bigl(\tfrac{x_1+x_2}{2}\Bigr)\ \le\ \frac{(\theta_2-\theta_1)^2}{16}\ \le\ \frac1{16}.$$
--
--   Tables 2 and 4 of the paper report the worst-case regret $0.0625=\tfrac1{16}$ for simple averaging. One perfectly informed expert and one uninformed expert under a uniform prior attain the bound ([the matching instance](p2m:theorem/445f31dd-db61-5a0c-b93e-7222c4080349)). By Lemma 3.3 (binary signals suffice), this theorem is the upper half of that table entry over all conditionally independent structures and all priors. It extends [the uniform-prior case](p2m:theorem/73daf95c-e04e-5aa7-8806-d16c90f03ac2) to every prior.
--
--   **Formalization Note** `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂` is the platform's explicit regret formula for binary signals, the sum over the four signal profiles. Here $f(x_1,x_2)=(x_1+x_2)/2$.
-- source:
--   arXiv:2604.24517v2, Table 2 and Table 4 (Simple Averaging, worst-case regret 0.0625); proof of Theorem 3.2 (binary-signal regret L(f | Θ, π)) and Lemma 3.3

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_avg_le (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ (θ₂ - θ₁) ^ 2 / 16 := by sorry
end PriorAgnosticAgg
