-- Prove2me | Theorems.hex_1b.hex_36.Thm_PrimeGap186_trial_fragment_truncated_first_moment
-- name    : PrimeGap186.trial_fragment_truncated_first_moment
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:07:54.559045+00:00
-- url     : https://prove2.me/theorems/1b36fce0-d734-5300-84cd-2033e5e71404
-- title:
--   Capped Poisson fragments and the truncated first moment in mesh units
-- statement:
--   Restrict the physical law to configurations with no fragment above k mesh units. Write T for the total in mesh units. For each of the three energy cutoffs and every positive x, show that integrating T over $T<x$ equals integrating the length of the allowed insertion interval $\min(k,(x-T)_+)$. The restricted law is not renormalized.
-- source:
--   Fragment renewal subgoal, Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/6adac6c6-a4cb-5237-8d20-a2dc357c8366 . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem trial_fragment_truncated_first_moment :
    let T := fun a : FiniteMeasure ℝ => (a.mass : ℝ) / (trialMesh : ℝ)
    let ν := fun k : ℕ => trialPhysicalMeasure.restrict
      {a : FiniteMeasure ℝ | (a : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}
    ∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ x : ℝ, 0 < x →
      (∫ a, (if T a < x then T a else 0) ∂(ν k)) =
        ∫ a, min (k:ℝ) (max (x - T a) 0) ∂(ν k) := by sorry

end PrimeGap186
