-- Prove2me | Theorems.hex_26.hex_4a.Thm_IntersubjGPT_remark_outcome_counts
-- name    : IntersubjGPT.remark_outcome_counts
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:04.412965+00:00
-- url     : https://prove2.me/theorems/264a3db1-a67d-5ebe-8ba1-858ec137a182
-- title:
--   Remark (p. 9) — the IS/CIS gap needs ≥ 3 outcomes, the ES/CIS gap ≥ 4 outcomes
-- statement:
--   Let $S$ be a GPT system and $A$ a measurement with outcome set $X$.
--
--   1. If $|X|\le2$, then $A$ is intersubjective if and only if it is completely intersubjective.
--   2. If $|X|\le3$, then $A$ is elementwise sharp if and only if it is completely intersubjective.
--
--   Thus the gap between intersubjectivity and complete intersubjectivity arises only with three or more outcomes, and that between elementwise sharpness and complete intersubjectivity only with four or more.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - reading: 'the gap ... arises only for measurements with three (four) or more outcomes' → for at most two (three) outcomes, intersubjective (elementwise sharp) is equivalent to completely intersubjective; reason: the reverse implications always hold (general inclusions), so the absence of a gap is exactly this equivalence
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, End Matter, Remark on outcome counts, p. 9

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Remark (End Matter, p. 9). The gap between intersubjectivity and complete intersubjectivity
arises only with three or more outcomes (with at most two outcomes, intersubjective ⇔ completely
intersubjective); the gap between elementwise sharpness and complete intersubjectivity arises
only with four or more outcomes (with at most three outcomes, elementwise sharp ⇔ completely
intersubjective). -/
theorem remark_outcome_counts {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (A : X → Sys.S → ℝ) (hA : A ∈ Meas (effects Sys.S) 1 X) :
    (Fintype.card X ≤ 2 →
        (IsIntersubjective (effects Sys.S) 1 A ↔ IsCompletelyIntersubjective (effects Sys.S) 1 A)) ∧
      (Fintype.card X ≤ 3 →
        (IsElementwiseSharp (effects Sys.S) 1 A ↔ IsCompletelyIntersubjective (effects Sys.S) 1 A)) := by sorry

end IntersubjGPT
