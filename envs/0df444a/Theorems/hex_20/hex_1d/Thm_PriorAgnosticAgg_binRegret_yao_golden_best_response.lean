-- Prove2me | Theorems.hex_20.hex_1d.Thm_PriorAgnosticAgg_binRegret_yao_golden_best_response
-- name    : PriorAgnosticAgg.binRegret_yao_golden_best_response
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:11:12.342703+00:00
-- url     : https://prove2.me/theorems/201dc3c0-f35e-5775-a1d1-6cb4fe188ea7
-- title:
--   The best response to the Theorem 5.1 adversary attains $\frac{5\sqrt5-11}{8}$
-- statement:
--   In the proof of Theorem 5.1, the adversary picks one of two conditionally independent binary-signal structures (Table 5) with probability $\tfrac12$ each:
--   1. $\pi_A$ has $\Theta_A=\{\tfrac{3-\sqrt5}{4},1\}$ and $\Pr[\theta=1]=\tfrac{3-\sqrt5}{2}$;
--   2. $\pi_B$ has $\Theta_B=\{0,\tfrac{1+\sqrt5}{4}\}$ and $\Pr[\theta=\tfrac{1+\sqrt5}4]=\tfrac{\sqrt5-1}{2}$.
--
--   The signal probabilities are those of Table 5. In both structures each expert reports $x_L=\tfrac{3-\sqrt5}{4}$ or $x_H=\tfrac{1+\sqrt5}{4}$, each with probability $\tfrac12$, so the marginal forecast distributions coincide. Consider the aggregator
--   $$f^*(x_L,x_L)=\tfrac{\sqrt5}{2}-1,\qquad f^*(x_H,x_H)=2-\tfrac{\sqrt5}{2},\qquad f^*(x_L,x_H)=f^*(x_H,x_L)=\tfrac12 .$$
--   It attains
--   $$\tfrac12L(f^*\mid\Theta_A,\pi_A\circ\pi_A)+\tfrac12L(f^*\mid\Theta_B,\pi_B\circ\pi_B)=\frac{5\sqrt5-11}{8}.$$
--
--   Together with the inequality that every aggregation function has expected regret at least $\frac{5\sqrt5-11}{8}$ against this adversary, this shows the infimum in the proof of Theorem 5.1 is exactly $\frac{5\sqrt5-11}8\approx0.022542$ and is attained by $f^*$.
--
--   **Formalization Note** $f^*$ is specified on the four report profiles and set to $\tfrac12$ elsewhere.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 5.1 and Table 5, pp. 20-22 (the aggregator's optimal forecast given the adversary's mixed strategy; lower bound (5 sqrt 5 - 11)/8)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_yao_golden_best_response :
    let f : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if x₁ = (3 - Real.sqrt 5) / 4 ∧ x₂ = (3 - Real.sqrt 5) / 4 then Real.sqrt 5 / 2 - 1
      else if x₁ = (1 + Real.sqrt 5) / 4 ∧ x₂ = (1 + Real.sqrt 5) / 4 then 2 - Real.sqrt 5 / 2
      else 1 / 2
    (binRegret f ((3 - Real.sqrt 5) / 4) 1 ((3 - Real.sqrt 5) / 2) ((3 - Real.sqrt 5) / 4) 1
          ((3 - Real.sqrt 5) / 4) 1 +
        binRegret f 0 ((1 + Real.sqrt 5) / 4) ((Real.sqrt 5 - 1) / 2) 0 ((1 + Real.sqrt 5) / 4)
          0 ((1 + Real.sqrt 5) / 4)) / 2 = (5 * Real.sqrt 5 - 11) / 8 := by sorry
end PriorAgnosticAgg
