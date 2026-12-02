-- Prove2me | solution 1 for DeGiorgi.isOpen_unitBallOuterShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:03:10.206412+00:00
-- url     : https://prove2.me/submissions/c54f2f0f-c718-41dc-83b1-5da48e8b6d6f

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution : IsOpen (unitBallOuterShell (d := d)) := by
  unfold unitBallOuterShell
  exact isOpen_lt continuous_const continuous_norm |>.inter
    (isOpen_lt continuous_norm continuous_const)
end DeGiorgi
