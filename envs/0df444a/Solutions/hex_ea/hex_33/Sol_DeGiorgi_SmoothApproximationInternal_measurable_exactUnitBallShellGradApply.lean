-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.measurable_exactUnitBallShellGradApply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:21:33.729276+00:00
-- url     : https://prove2.me/submissions/77d631d2-4884-4450-b63b-d6d921e59126

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_1b.hex_b9.Thm_DeGiorgi_SmoothApproximationInternal_continuousOn_exactUnitBallShellGradApply
import Theorems.hex_08.hex_b0.Thm_DeGiorgi_measurableSet_unitBallOuterShell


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
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d) :
    Measurable (exactUnitBallShellGradApply (d := d) ψ i) := by
  classical
  unfold exactUnitBallShellGradApply
  refine ContinuousOn.measurable_piecewise
    (hf := continuousOn_exactUnitBallShellGradApply (d := d) hψ i)
    (hg := continuousOn_const)
    measurableSet_unitBallOuterShell
end DeGiorgi.SmoothApproximationInternal
