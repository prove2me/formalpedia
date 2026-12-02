-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.measurable_exactUnitBallExtensionGradApply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:33.41402+00:00
-- url     : https://prove2.me/submissions/07f71e07-bf04-492a-baa9-df0da376f6b6

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_ea.hex_33.Thm_DeGiorgi_SmoothApproximationInternal_measurable_exactUnitBallShellGradApply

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
    Measurable (exactUnitBallExtensionGradApply (d := d) ψ i) := by
  classical
  unfold exactUnitBallExtensionGradApply
  have hball :
      Measurable (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) := by
    exact ((hψ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
      continuous_const).measurable
  exact Measurable.piecewise Metric.isOpen_ball.measurableSet
    hball (measurable_exactUnitBallShellGradApply (d := d) hψ i)
end DeGiorgi.SmoothApproximationInternal
