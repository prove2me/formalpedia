-- Prove2me | solution 1 for DeGiorgi.norm_fderiv_unitBallCutoff_of_mem_outerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:07:33.598822+00:00
-- url     : https://prove2.me/submissions/15d7ed41-f023-46aa-948d-2764cb99401b

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_c0.hex_7b.Thm_DeGiorgi_hasFDerivAt_unitBallCutoff_of_mem_outerShell

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    ‖fderiv ℝ (unitBallCutoff (d := d)) x‖ = 1 := by
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    rcases hx with ⟨h1, _h2⟩
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  have hnorm : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    differentiableAt_id.norm ℝ hx0
  have hfd_cutoff :=
    hasFDerivAt_unitBallCutoff_of_mem_outerShell (d := d) hx
  rw [hfd_cutoff.fderiv, norm_neg]
  simpa using norm_fderiv_norm hnorm
end DeGiorgi
