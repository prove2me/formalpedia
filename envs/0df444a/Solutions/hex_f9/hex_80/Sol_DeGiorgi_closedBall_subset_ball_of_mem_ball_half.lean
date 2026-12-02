-- Prove2me | solution 1 for DeGiorgi.closedBall_subset_ball_of_mem_ball_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:33.481602+00:00
-- url     : https://prove2.me/submissions/e44dc106-a476-42a1-8739-76a1d7b625a9

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {x₀ x : E} {R r : ℝ}
    (hx : x ∈ Metric.ball x₀ (R / 2)) (_hr : 0 ≤ r) (hrR : r ≤ R / 2) :
    Metric.closedBall x r ⊆ Metric.ball x₀ R := by
  intro z hz
  have hx' : dist x x₀ < R / 2 := by simpa using hx
  have hz' : dist z x ≤ r := by simpa using hz
  refine Metric.mem_ball.mpr ?_
  calc
    dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle _ _ _
    _ < r + R / 2 := by linarith
    _ ≤ R := by linarith
end DeGiorgi
