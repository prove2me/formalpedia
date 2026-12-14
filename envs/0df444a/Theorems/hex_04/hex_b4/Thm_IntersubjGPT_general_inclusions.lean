-- Prove2me | Theorems.hex_04.hex_b4.Thm_IntersubjGPT_general_inclusions
-- name    : IntersubjGPT.general_inclusions
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:15.131938+00:00
-- url     : https://prove2.me/theorems/04b49736-128b-5da1-bb4b-86df23618f94
-- title:
--   p. 4 — completely intersubjective ⇒ elementwise sharp ⇒ intersubjective; extremal ⇒ intersubjective
-- statement:
--   Let $S$ be a GPT system and $A\in M_S(X)$ a measurement.
--
--   1. If $A$ is completely intersubjective, then $A$ is elementwise sharp.
--   2. If $A$ is elementwise sharp, then $A$ is intersubjective.
--   3. If $A$ is an extreme point of $M_S(X)$, then $A$ is intersubjective.
--
--   These are the inclusions of Fig. 2(a).
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source: none.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Relationships among conditions, general inclusions, p. 4

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- p. 4, Relationships among conditions. In any GPT: completely intersubjective ⇒ elementwise
sharp ⇒ intersubjective, and every extreme point of `M_S(X)` is intersubjective. -/
theorem general_inclusions {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (A : X → Sys.S → ℝ) (hA : A ∈ Meas (effects Sys.S) 1 X) :
    (IsCompletelyIntersubjective (effects Sys.S) 1 A → IsElementwiseSharp (effects Sys.S) 1 A) ∧
      (IsElementwiseSharp (effects Sys.S) 1 A → IsIntersubjective (effects Sys.S) 1 A) ∧
      (A ∈ Set.extremePoints ℝ (Meas (effects Sys.S) 1 X) → IsIntersubjective (effects Sys.S) 1 A) := by sorry

end IntersubjGPT
