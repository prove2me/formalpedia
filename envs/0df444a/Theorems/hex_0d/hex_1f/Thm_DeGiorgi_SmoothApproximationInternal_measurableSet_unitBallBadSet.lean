-- Prove2me | Theorems.hex_0d.hex_1f.Thm_DeGiorgi_SmoothApproximationInternal_measurableSet_unitBallBadSet
-- name    : DeGiorgi.SmoothApproximationInternal.measurableSet_unitBallBadSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:21:43.663865+00:00
-- url     : https://prove2.me/theorems/0d1f064f-2ea8-5484-b450-36d5b28c130b
-- title:
--   Smooth Approximation Internal: measurable Set unit Ball Bad Set
-- statement:
--   The Smooth Approximation Internal construction uses the measurable Set unit Ball Bad Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L643-L647
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L643-L647

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]

theorem DeGiorgi.SmoothApproximationInternal.measurableSet_unitBallBadSet (ε : ℝ) :
    MeasurableSet (unitBallBadSet (d := d) ε) := by sorry
