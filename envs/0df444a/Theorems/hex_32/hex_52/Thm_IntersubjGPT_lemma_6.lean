-- Prove2me | Theorems.hex_32.hex_52.Thm_IntersubjGPT_lemma_6
-- name    : IntersubjGPT.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:24.828572+00:00
-- url     : https://prove2.me/theorems/3252c1f1-2b72-53ea-8827-bcc6087ee4c7
-- title:
--   Lemma 6 — a finite-dimensional non-classical system has a three-outcome intersubjective, not completely intersubjective measurement
-- statement:
--   Let $S$ be a GPT system whose state space lies in a finite-dimensional real vector space, and suppose $S$ is not classical (not a simplex). Then there is a three-outcome measurement $A\in M_S(3)$ that is intersubjective but not completely intersubjective.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - reading: a finite-dimensional system → a GPT system whose state space lies in a finite-dimensional real normed space (its canonical topology); reason: every Hausdorff vector-space topology on a finite-dimensional space is the canonical one
--   - reading: classical (non-classical) → the state space is (is not) a simplex: the convex hull of finitely many affinely independent points; reason: p. 2: 'the state space of a classical system is given by a simplex'
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Lemma 6, p. 9

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Lemma 6 (p. 9). In any finite-dimensional non-classical system there is a three-outcome
measurement that is intersubjective but not completely intersubjective. -/
theorem lemma_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Sys : GPTSystem E)
    (hncl : ¬ IsClassical Sys.S) :
    ∃ A : Fin 3 → Sys.S → ℝ, A ∈ Meas (effects Sys.S) 1 (Fin 3) ∧ IsIntersubjective (effects Sys.S) 1 A ∧
      ¬ IsCompletelyIntersubjective (effects Sys.S) 1 A := by sorry

end IntersubjGPT
