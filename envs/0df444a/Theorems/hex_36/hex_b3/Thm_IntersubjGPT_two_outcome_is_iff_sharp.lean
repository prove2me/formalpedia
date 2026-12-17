-- Prove2me | Theorems.hex_36.hex_b3.Thm_IntersubjGPT_two_outcome_is_iff_sharp
-- name    : IntersubjGPT.two_outcome_is_iff_sharp
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:15.407737+00:00
-- url     : https://prove2.me/theorems/36b30921-adbd-5ffe-a7cb-5ca3b103f145
-- title:
--   End Matter (p. 8) — a two-outcome measurement is α-intersubjective iff (1+α)/2-sharp
-- statement:
--   Let $S$ be a GPT system and $A$ a measurement with exactly two outcomes. For every $\alpha\in\mathbb R$,
--   $$A\text{ is }\alpha\text{-intersubjective}\iff A\text{ is }\tfrac{1+\alpha}{2}\text{-sharp}.$$
--
--   For two outcomes the two quantifications therefore coincide; this is used for the qubit computation of Proposition S.5.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - encoding: a two-outcome measurement (n = 2) → a measurement over a finite type X with Fintype.card X = 2; reason: same instances
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, End Matter, two-outcome equivalence after Lemma 5, p. 8

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- End Matter, p. 8 (after Lemma 5). A two-outcome measurement is α-intersubjective if and
only if it is `(1 + α)/2`-sharp, for every real `α`. -/
theorem two_outcome_is_iff_sharp {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (hX : Fintype.card X = 2) (A : X → Sys.S → ℝ)
    (hA : A ∈ Meas (effects Sys.S) 1 X) (α : ℝ) :
    IsAlphaIntersubjective (effects Sys.S) 1 α A ↔ IsAlphaSharp (effects Sys.S) 1 ((1 + α) / 2) A := by sorry

end IntersubjGPT
