-- Prove2me | Theorems.hex_09.hex_ab.Thm_DeGiorgi_SmoothApproximationInternal_continuousOn_unitBallShellFormula_outerShell
-- name    : DeGiorgi.SmoothApproximationInternal.continuousOn_unitBallShellFormula_outerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:09.014684+00:00
-- url     : https://prove2.me/theorems/09abe015-cc9e-4b35-b93d-443e457667b3
-- title:
--   Smooth Approximation Internal: continuous On unit Ball Shell Formula outer Shell
-- statement:
--   The Smooth Approximation Internal construction uses the continuous On unit Ball Shell Formula outer Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L536-L544
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L536-L544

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

theorem DeGiorgi.SmoothApproximationInternal.continuousOn_unitBallShellFormula_outerShell
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContinuousOn (unitBallShellFormula (d := d) ψ) (unitBallOuterShell (d := d)) := by sorry
