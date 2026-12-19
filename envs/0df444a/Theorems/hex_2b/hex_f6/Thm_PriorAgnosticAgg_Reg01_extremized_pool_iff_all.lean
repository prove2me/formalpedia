-- Prove2me | Theorems.hex_2b.hex_f6.Thm_PriorAgnosticAgg_Reg01_extremized_pool_iff_all
-- name    : PriorAgnosticAgg.Reg01_extremized_pool_iff_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:36:15.825118+00:00
-- url     : https://prove2.me/theorems/2bf62e20-7baa-5e7b-ab57-de8c1b58673c
-- title:
--   Two-expert model: extremized pool $t_k$ is minimax iff $k\le2$ (all $k\ge0$)
-- statement:
--   **Two-expert classification of extremized pools, for all exponents.** Consider the paper's two-expert model with a binary state that is determined by the experts' joint information (Section 3). Let $R_{01}(f)$ be the worst-case expected squared regret of an aggregator $f$ in this model; its minimax value is $\tfrac14$. For $k\ge0$ let
--   $$t_k(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},\qquad A=\frac{x_1+x_2}2 .$$
--   Then for every $k\ge0$,
--   $$R_{01}(t_k)=\tfrac14\iff k\le2 .$$
--
--   This extends the two-expert classification from $k\ge\tfrac15$ to all nonnegative exponents. It matches the classification for general information structures: in both models extremizing the average by a power $k$ is robust exactly up to $k=2$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`).
-- source:
--   arXiv:2604.24517v2, Section 3 (two experts, binary state revealed by the joint information) and Theorem 3.2: minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_extremized_pool_iff_all :
    ∀ k : ℝ, 0 ≤ k →
      (Reg.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by sorry
end PriorAgnosticAgg
