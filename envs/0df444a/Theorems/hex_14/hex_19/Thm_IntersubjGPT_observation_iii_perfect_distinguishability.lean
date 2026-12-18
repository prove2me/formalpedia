-- Prove2me | Theorems.hex_14.hex_19.Thm_IntersubjGPT_observation_iii_perfect_distinguishability
-- name    : IntersubjGPT.observation_iii_perfect_distinguishability
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:29.854669+00:00
-- url     : https://prove2.me/theorems/1419a75e-e7b5-58ee-8368-31d057eacecd
-- title:
--   Statement (iii), p. 5 (corrected: nonzero outcomes) — a completely intersubjective measurement perfectly distinguishes some states
-- statement:
--   Let $S$ be a GPT system and $A=(a_x)_{x\in X}$ a completely intersubjective measurement none of whose outcomes is the zero effect. Then there are states $(s_x)_{x\in X}$ with $a_x(s_x)=1$ for every $x$, i.e. $(s_x)$ is perfectly distinguished by $A$.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - correction: every completely intersubjective measurement → completely intersubjective measurements with a_x ≠ 0_S for every x; reason: for nonempty S, A = (1_S, 0_S) is completely intersubjective but no state s has 0_S(s) = 1; the paper's own justification uses 'for any sharp effect a ≠ 0_S there is a state s with a(s) = 1' (p. 5). Excluded cases: measurements with a zero outcome
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, statement (iii), p. 5

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Statement (iii), p. 5 (corrected: nonzero outcomes). Every completely intersubjective
measurement with no zero outcome perfectly distinguishes some family of states. -/
theorem observation_iii_perfect_distinguishability {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (A : X → Sys.S → ℝ) (hA : A ∈ Meas (effects Sys.S) 1 X)
    (hCIS : IsCompletelyIntersubjective (effects Sys.S) 1 A) (hne : ∀ x, A x ≠ 0) :
    ∃ s : X → Sys.S, PerfectlyDistinguishes A s := by sorry

end IntersubjGPT
