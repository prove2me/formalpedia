-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.unitBallApproxEps_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:11:33.780081+00:00
-- url     : https://prove2.me/submissions/de0cfd13-1f16-4eb2-b1c3-54985720aa4d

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
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution (n : ℕ) :
    unitBallApproxEps n < 1 := by
  unfold unitBallApproxEps
  have hpos : 0 < (n : ℝ) + 5 := by positivity
  field_simp [hpos.ne']
  linarith
end DeGiorgi.SmoothApproximationInternal
