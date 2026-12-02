-- Prove2me | Theorems.hex_0a.hex_f4.Thm_DeGiorgi_SmoothApproximationInternal_exactUnitBallExtensionGradApply_eq_candidate
-- name    : DeGiorgi.SmoothApproximationInternal.exactUnitBallExtensionGradApply_eq_candidate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:01.441732+00:00
-- url     : https://prove2.me/theorems/0af423e2-8a69-5618-a1c3-e91d23cb5632
-- title:
--   Smooth Approximation Internal: exact Unit Ball Extension Grad Apply eq candidate
-- statement:
--   The Smooth Approximation Internal construction uses the exact Unit Ball Extension Grad Apply eq candidate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L605-L627
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L605-L627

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

theorem DeGiorgi.SmoothApproximationInternal.exactUnitBallExtensionGradApply_eq_candidate
    {ψ : E → ℝ} (i : Fin d) :
    exactUnitBallExtensionGradApply (d := d) ψ i =
      fun x => smoothUnitBallExtensionGradCandidate (d := d) ψ x i := by sorry
