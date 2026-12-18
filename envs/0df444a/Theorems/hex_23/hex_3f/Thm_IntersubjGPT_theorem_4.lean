-- Prove2me | Theorems.hex_23.hex_3f.Thm_IntersubjGPT_theorem_4
-- name    : IntersubjGPT.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:46.753404+00:00
-- url     : https://prove2.me/theorems/233f84d1-f8d2-5b8f-8116-8c5cbf4be455
-- title:
--   Theorem 4 — a finite-dimensional system is classical iff every intersubjective measurement is completely intersubjective
-- statement:
--   Let $S$ be a GPT system whose state space lies in a finite-dimensional real vector space. Then
--   $$S\text{ is classical (a simplex)}\iff\text{every intersubjective finite-outcome measurement on }S\text{ is completely intersubjective.}$$
--
--   The gap between intersubjectivity and complete intersubjectivity is therefore an operational signature of non-classicality: in every non-classical theory, objectivity of outcomes can be lost by coarse-graining.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - reading: a finite-dimensional system → a GPT system whose state space lies in a finite-dimensional real normed space (its canonical topology); reason: every Hausdorff vector-space topology on a finite-dimensional space is the canonical one
--   - reading: classical (non-classical) → the state space is (is not) a simplex: the convex hull of finitely many affinely independent points; reason: p. 2: 'the state space of a classical system is given by a simplex'
--   - reading: all intersubjective measurements → all intersubjective finite-outcome measurements (Definition 1), over every finite outcome set; reason: Theorem 4 belongs to the main text, whose measurements are finite-outcome; Definition S.1 is only used in Appendix S4
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Theorem 4, p. 4

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Theorem 4 (p. 4). A finite-dimensional system is classical (its state space is a simplex) if
and only if every intersubjective measurement on it is completely intersubjective. -/
theorem theorem_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Sys : GPTSystem E) :
    IsClassical Sys.S ↔
      ∀ (X : Type) [Fintype X] (A : X → Sys.S → ℝ), A ∈ Meas (effects Sys.S) 1 X →
        IsIntersubjective (effects Sys.S) 1 A → IsCompletelyIntersubjective (effects Sys.S) 1 A := by sorry

end IntersubjGPT
