-- Prove2me | Theorems.hex_1b.hex_b9.Thm_DeGiorgi_SmoothApproximationInternal_continuousOn_exactUnitBallShellGradApply
-- name    : DeGiorgi.SmoothApproximationInternal.continuousOn_exactUnitBallShellGradApply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:16:57.305369+00:00
-- url     : https://prove2.me/theorems/1bb9c9fa-7c78-55a0-b631-b39ea3c7d35a
-- title:
--   Smooth Approximation Internal: continuous On exact Unit Ball Shell Grad Apply
-- statement:
--   The Smooth Approximation Internal construction uses the continuous On exact Unit Ball Shell Grad Apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L567-L578
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L567-L578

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

theorem DeGiorgi.SmoothApproximationInternal.continuousOn_exactUnitBallShellGradApply
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d) :
    ContinuousOn
      (fun x => (fderiv ℝ (unitBallShellFormula (d := d) ψ) x) (EuclideanSpace.single i 1))
      (unitBallOuterShell (d := d)) := by sorry
