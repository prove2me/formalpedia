-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.measurable_exactUnitBallExtensionModel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:47.392892+00:00
-- url     : https://prove2.me/submissions/ca3b7f6f-e59b-495a-8b35-9150d3c0e37e

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_79.hex_6f.Thm_DeGiorgi_SmoothApproximationInternal_measurable_exactUnitBallShellOrZero

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Measurable (exactUnitBallExtensionModel (d := d) ψ) := by
  classical
  unfold exactUnitBallExtensionModel
  exact Measurable.piecewise Metric.isClosed_closedBall.measurableSet
    hψ.continuous.measurable (measurable_exactUnitBallShellOrZero (d := d) hψ)
end DeGiorgi.SmoothApproximationInternal
