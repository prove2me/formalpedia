-- Prove2me | Theorems.hex_1b.hex_99.Thm_IntersubjGPT_example_5
-- name    : IntersubjGPT.example_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:34.640659+00:00
-- url     : https://prove2.me/theorems/1b9986b9-f0dc-550c-99c7-7956867c9bf7
-- title:
--   Example 5 — the direct sum of Examples 3 and 4 is elementwise sharp but neither extremal nor completely intersubjective
-- statement:
--   Let $S_1$ be the square model of Example 3 and $S_2$ the state space of Example 4, $S_1\oplus S_2=\{(\lambda s_1,(1-\lambda)s_2):\lambda\in[0,1],s_i\in S_i\}$, and $A\oplus B$ the direct sum of the measurement $A$ of Example 3 and the measurement $A$ of Example 4: $c_z(\lambda s_1+(1-\lambda)s_2)=\lambda a_z(s_1)$ on the two outcomes of Example 3 and $(1-\lambda)b_z(s_2)$ on the four outcomes of Example 4. This direct sum exists, and it is a six-outcome measurement that is elementwise sharp but neither an extreme point of $M_{S_1\oplus S_2}(6)$ nor completely intersubjective.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - reading: S₁ ⊕ S₂ := {λs₁ + (1−λ)s₂} (defined 'informally') → {(λs₁, (1−λ)s₂)} ⊆ ℝ³ × ℝ⁵, the direct sum of the cones; reason: the formula for c_z reads λ, s₁, s₂ off a point, which requires the two state spaces in complementary positions
--   - encoding: the direct sum A ⊕ B → any C satisfying the defining formula, together with the existence of one; reason: the formula determines C on every point of S₁ ⊕ S₂
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Example 5, p. 8

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_30.hex_6b.Def_IntersubjGPT_Examples

namespace IntersubjGPT

/-- Example 5 (p. 8). On the direct sum of the state spaces of Examples 3 and 4, the direct sum of
the measurements of Examples 3 and 4 exists and is elementwise sharp but neither extremal nor
completely intersubjective. -/
theorem example_5 :
    (∃ C : Fin 2 ⊕ Fin 4 → directSumState squareState ex4State → ℝ,
        IsDirectSumMeasurement squareA ex4A C) ∧
      ∀ C : Fin 2 ⊕ Fin 4 → directSumState squareState ex4State → ℝ,
        IsDirectSumMeasurement squareA ex4A C →
          C ∈ Meas (effects (directSumState squareState ex4State)) 1 (Fin 2 ⊕ Fin 4) ∧
          IsElementwiseSharp (effects (directSumState squareState ex4State)) 1 C ∧
          C ∉ Set.extremePoints ℝ
            (Meas (effects (directSumState squareState ex4State)) 1 (Fin 2 ⊕ Fin 4)) ∧
          ¬ IsCompletelyIntersubjective (effects (directSumState squareState ex4State)) 1 C := by sorry

end IntersubjGPT
