-- Prove2me | Theorems.hex_0e.hex_13.Thm_DeGiorgi_myCutoff_contDiff
-- name    : DeGiorgi.myCutoff_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:47:05.914887+00:00
-- url     : https://prove2.me/theorems/0e138c6c-a362-51e7-8639-6114c2dc6b6f
-- title:
--   De Giorgi: my Cutoff cont Diff
-- statement:
--   The De Giorgi construction uses the my Cutoff cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L123-L155
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L123-L155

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

theorem DeGiorgi.myCutoff_contDiff {x₀ : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ (⊤ : ℕ∞) (myCutoff x₀ r R) := by sorry
