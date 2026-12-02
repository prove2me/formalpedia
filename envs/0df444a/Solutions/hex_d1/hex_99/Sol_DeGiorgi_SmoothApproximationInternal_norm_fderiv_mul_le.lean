-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.norm_fderiv_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:16:26.624034+00:00
-- url     : https://prove2.me/submissions/cd86e6b5-88f5-43be-8c14-89ea408a27e7

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore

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
    {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤
      |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := by
  have hfg :
      fderiv ℝ (fun y => f y * g y) x =
        f x • fderiv ℝ g x + g x • fderiv ℝ f x := by
    exact (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  calc
    ‖fderiv ℝ (fun y => f y * g y) x‖
        = ‖f x • fderiv ℝ g x + g x • fderiv ℝ f x‖ := by rw [hfg]
    _ ≤ ‖f x • fderiv ℝ g x‖ + ‖g x • fderiv ℝ f x‖ := norm_add_le _ _
    _ = |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := by
          simp [norm_smul]
end DeGiorgi.SmoothApproximationInternal
