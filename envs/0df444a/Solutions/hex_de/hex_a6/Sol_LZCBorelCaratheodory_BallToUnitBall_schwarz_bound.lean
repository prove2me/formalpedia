-- Prove2me | solution 1 for LZCBorelCaratheodory.BallToUnitBall.schwarz_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:45:42.978865+00:00
-- url     : https://prove2.me/submissions/e3b1c854-f472-4082-8824-96b8ad51c7da

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory

set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section
open LZCBorelCaratheodory.BallToUnitBall
namespace LZCBorelCaratheodory.BallToUnitBall
theorem _root_.solution {R : ℝ} (f : BallToUnitBall R) {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    ‖f.toFun z‖ ≤ ‖z‖ / R := by
  have h_R : 0 < R := Metric.nonempty_ball.mp ⟨z, hz⟩
  -- Apply mathlib's Schwarz lemma
  have h_maps' : Set.MapsTo f.toFun (Metric.ball 0 R) (Metric.closedBall (f.toFun 0) 1) := by
    rw [f.maps_zero]
    exact f.maps_to
  have key : dist (f.toFun z) (f.toFun 0) ≤ 1 / R * dist z 0 :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball f.differentiable h_maps' hz
  rw [f.maps_zero] at key
  simp only [dist_zero_right] at key
  calc ‖f.toFun z‖ ≤ 1 / R * ‖z‖ := key
    _ = ‖z‖ / R := by ring
end LZCBorelCaratheodory.BallToUnitBall
