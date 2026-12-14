-- Prove2me | Theorems.hex_15.hex_0b.Thm_IntersubjGPT_lemma_5
-- name    : IntersubjGPT.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:01.808478+00:00
-- url     : https://prove2.me/theorems/150b0eee-7a8e-530f-b57a-c3e4819f7f42
-- title:
--   Lemma 5 — α-sharp ⇒ (1−(n²−n)(1−α))-intersubjective; α-intersubjective ⇒ (1+α)/2-sharp
-- statement:
--   Let $S$ be a GPT system and $A=(a_x)_{x\in X}$ a measurement with $n=|X|$ outcomes, and let $\alpha\in\mathbb R$.
--
--   1. If $A$ is $\alpha$-sharp, then $A$ is $\big(1-(n^2-n)(1-\alpha)\big)$-intersubjective.
--   2. If $A$ is $\alpha$-intersubjective, then $A$ is $\tfrac{1+\alpha}{2}$-sharp.
--
--   This quantitative comparison of intersubjectivity and sharpness yields Proposition 1 and the two-outcome equivalence.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - encoding: an n-outcome measurement → a measurement over a finite type X with n = Fintype.card X; reason: same instances
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Lemma 5, p. 8

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Lemma 5 (arXiv:2603.01575v2, p. 8). In any GPT system, for every real `α` and every
measurement `A` with `n = |X|` outcomes: (i) if `A` is α-sharp then it is
`(1 − (n² − n)(1 − α))`-intersubjective; (ii) if `A` is α-intersubjective then it is
`(1 + α)/2`-sharp. -/
theorem lemma_5 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (A : X → Sys.S → ℝ) (hA : A ∈ Meas (effects Sys.S) 1 X) (α : ℝ) :
    (IsAlphaSharp (effects Sys.S) 1 α A →
        IsAlphaIntersubjective (effects Sys.S) 1
          (1 - ((Fintype.card X : ℝ) ^ 2 - (Fintype.card X : ℝ)) * (1 - α)) A) ∧
      (IsAlphaIntersubjective (effects Sys.S) 1 α A →
        IsAlphaSharp (effects Sys.S) 1 ((1 + α) / 2) A) := by sorry

end IntersubjGPT
