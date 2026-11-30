-- Prove2me | solution 1 for OAI.PiExponent.DeterminantContradiction.weighted_simplex_region_card_bound
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-17T03:00:32.577642+00:00
-- url     : https://prove2.me/submissions/2eb9c3f4-bda7-47a1-a3f6-d4df0ffbbef5

import Definitions.hex_04.hex_00.Def_OAI_NumberTheory_PiExponent_Analysis_AnalyticAggregate_RemainderData
import Definitions.hex_75.hex_6c.Def_OAI_NumberTheory_PiExponent_WeightedSimplexRegion
import Theorems.hex_2b.hex_89.Thm_OAI_PiExponent_DeterminantContradiction_weighted_simplex_region_cube_cover
import Theorems.hex_ee.hex_9c.Thm_OAI_PiExponent_DeterminantContradiction_weighted_simplex_cube_union_volume
import Theorems.hex_3d.hex_98.Thm_OAI_PiExponent_DeterminantContradiction_weighted_simplex_toReal_le_card_of_cube_cover

open scoped BigOperators Topology
open Filter
open OAI.PiExponent OAI.PiExponent.DeterminantContradiction
open OAI.PiExponent.LiteralAnalytic

theorem solution
    (m : ℕ) (w : Fin m → ℝ) (T : ℝ)
    (hw : ∀ i, 0 < w i) (hT : 0 ≤ T) :
    ENNReal.toReal (MeasureTheory.volume (weightedSimplexRegion w T)) ≤
      ((OAI.PiExponent.realWeightedSimplex w T).card : ℝ) := by
  apply OAI.PiExponent.DeterminantContradiction.weighted_simplex_toReal_le_card_of_cube_cover
    m w T hT
  · exact OAI.PiExponent.DeterminantContradiction.weighted_simplex_region_cube_cover
      m w T hw hT
  · exact OAI.PiExponent.DeterminantContradiction.weighted_simplex_cube_union_volume
      m w T