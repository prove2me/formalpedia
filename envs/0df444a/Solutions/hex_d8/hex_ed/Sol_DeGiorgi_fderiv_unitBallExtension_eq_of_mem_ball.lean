-- Prove2me | solution 1 for DeGiorgi.fderiv_unitBallExtension_eq_of_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:07:36.616865+00:00
-- url     : https://prove2.me/submissions/47c4fe6a-9ce5-46e4-8adf-d582de722538

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_21.hex_91.Thm_DeGiorgi_unitBallExtension_eq_of_mem_ball


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    fderiv ℝ (unitBallExtension (d := d) u) x = fderiv ℝ u x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  exact unitBallExtension_eq_of_mem_ball (d := d) hy
end DeGiorgi
