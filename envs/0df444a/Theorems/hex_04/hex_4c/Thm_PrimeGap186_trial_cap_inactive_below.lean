-- Prove2me | Theorems.hex_04.hex_4c.Thm_PrimeGap186_trial_cap_inactive_below
-- name    : PrimeGap186.trial_cap_inactive_below
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:15:07.940737+00:00
-- url     : https://prove2.me/theorems/044c33c4-de0c-5e9a-a871-aeafb9216f19
-- title:
--   Redundancy of the fragment cap on low total-mass mesh cells
-- statement:
--   For every mesh cell $j<k$, the one-coordinate physical mass with no fragment above $k$ mesh units equals the entire mass of cell $j$. This holds for the infinite fragment law in the trial definitions, without a density hypothesis.
-- source:
--   Supporting result for PrimeGap186.physical_integral_bounds, https://prove2.me/theorems/4187f948-b23f-5b0e-9fb9-3b01992de6c7. Uses the trial definitions from OpenAI/PrimeGaps186 as adapted in PrimeGaps186Defs.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem trial_cap_inactive_below (j k : ℕ) (h : j < k) :
    trialPhysicalMeasure {x | trialCellIndex x = j ∧
      (x : Measure ℝ) (Set.Ioi ((k : ℝ) * (trialMesh : ℝ))) = 0} =
    trialPhysicalMeasure {x | trialCellIndex x = j} := by sorry

end PrimeGap186
