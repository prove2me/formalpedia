-- Prove2me | Theorems.hex_08.hex_a8.Thm_IntersubjGPT_example_3
-- name    : IntersubjGPT.example_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:28.172604+00:00
-- url     : https://prove2.me/theorems/08a84cf9-dbf2-52d5-9da0-b215b553a9e3
-- title:
--   Example 3 — in the square model ½B + ½C is completely intersubjective but not extremal
-- statement:
--   In the square model $S=\{(x_1,x_2,1):|x_1|\le1,|x_2|\le1\}$ let $b_\pm(x)=\tfrac12(x_3\pm x_1)$, $c_\pm(x)=\tfrac12(x_3\pm x_2)$, $B=(b_+,b_-)$, $C=(c_+,c_-)$ and $A=\tfrac12B+\tfrac12C$. Then $A$ is a two-outcome measurement that is completely intersubjective but not an extreme point of $M_S(2)$.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - reading: A := ½B + ½C → the outcome-wise mixture (½b₊ + ½c₊, ½b₋ + ½c₋), a two-outcome measurement; reason: the mixture of two measurements is defined outcome-wise on p. 3, and the proof on p. 13 uses exactly these two effects
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Example 3, p. 8

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_30.hex_6b.Def_IntersubjGPT_Examples

namespace IntersubjGPT

/-- Example 3 (p. 8; proof p. 13). In the square model, `A = ½B + ½C` with
`b±(x) = ½(x₃ ± x₁)`, `c±(x) = ½(x₃ ± x₂)` is completely intersubjective but not extremal. -/
theorem example_3 :
    squareA ∈ Meas (effects squareState) 1 (Fin 2) ∧
      IsCompletelyIntersubjective (effects squareState) 1 squareA ∧
      squareA ∉ Set.extremePoints ℝ (Meas (effects squareState) 1 (Fin 2)) := by sorry

end IntersubjGPT
