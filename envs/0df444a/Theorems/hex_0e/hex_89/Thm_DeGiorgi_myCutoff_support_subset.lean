-- Prove2me | Theorems.hex_0e.hex_89.Thm_DeGiorgi_myCutoff_support_subset
-- name    : DeGiorgi.myCutoff_support_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:47:05.232812+00:00
-- url     : https://prove2.me/theorems/0e89c65b-b093-557c-89aa-c8cf750b733b
-- title:
--   De Giorgi: my Cutoff support subset
-- statement:
--   The De Giorgi construction uses the my Cutoff support subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L115-L120
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L115-L120

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.myCutoff_support_subset (x₀ : E) {r R : ℝ} (hrR : r < R) :
    tsupport (myCutoff x₀ r R) ⊆ Metric.closedBall x₀ R := by sorry
