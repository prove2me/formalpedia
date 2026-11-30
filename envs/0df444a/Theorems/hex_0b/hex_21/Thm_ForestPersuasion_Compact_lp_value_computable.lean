-- Prove2me | Theorems.hex_0b.hex_21.Thm_ForestPersuasion_Compact_lp_value_computable
-- name    : ForestPersuasion.Compact.lp_value_computable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:16:58.431763+00:00
-- url     : https://prove2.me/theorems/0b2129ce-2df8-51a4-94a3-2e66d5c24cd2
-- title:
--   Exact polynomial-time computation of the compact LP optimum
-- statement:
--   There are a function $g$ from valid instances to rationals and a single polynomial-time Turing machine (input: the binary instance encoding; output: the binary encoding of a rational by sign, numerator and denominator) computing $g$, such that for every valid instance $I$ whose compact LP is feasible and has bounded objective,
--
--   $$g(I)=\max\{x_{\mathrm{val}}: x \text{ a real feasible point of the compact LP of } I\}.$$
--
--   The machine generates the integer program, runs an exact polynomial-time rational LP solver that returns an optimality, infeasibility or unboundedness certificate, and outputs the value coordinate of the optimal primal point; weak duality shows that this coordinate is the maximum over all real feasible points.
-- source:
--   Zabarnyi, Designing Information in a Forest: Algorithmic Aspects, STOC 2027 submission #271, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/271.pdf, Theorem 9, p. 11; exact rational LP solving (Grötschel–Lovász–Schrijver)

import Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP
import Mathlib.Computability.TuringMachine.Computable

namespace ForestPersuasion.Compact
open ForestPersuasion.Symmetric

/-- One polynomial-time machine computes, on every valid instance whose compact LP is feasible and
bounded, the exact optimum value of that LP. -/
theorem lp_value_computable :
    ∃ g : Instance → ℚ, Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat g) ∧
      ∀ I : Instance, (∃ x, Feasible I.val x) →
        (∃ C : ℝ, ∀ x, Feasible I.val x → x vVal ≤ C) →
        IsGreatest {v : ℝ | ∃ x, Feasible I.val x ∧ x vVal = v} (g I : ℝ) := by
  sorry

end ForestPersuasion.Compact
