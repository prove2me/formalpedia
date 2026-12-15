-- Prove2me | solution 1 for HilbertTwelfth.kronecker_weber_rationals
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:03:40.967133+00:00
-- url     : https://prove2.me/submissions/52e629b9-7a95-42c0-974f-4f213e6d71d8

import Mathlib
import Definitions.hex_f1.hex_4e.Def_HilbertTwelfth_AnalyticGenerator
open HilbertTwelfth
theorem solution : Nonempty (AnalyticGenerator ℚ) := by
  refine ⟨⟨id, Set.univ, analyticOn_id, Set.univ, ?_⟩⟩
  intro L _ _
  rw [Set.image_id]
  intro x _
  exact IntermediateField.subset_adjoin ℚ Set.univ (Set.mem_univ x)

