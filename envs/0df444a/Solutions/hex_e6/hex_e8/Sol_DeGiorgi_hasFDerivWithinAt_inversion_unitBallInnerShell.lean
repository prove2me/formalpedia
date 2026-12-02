-- Prove2me | solution 1 for DeGiorgi.hasFDerivWithinAt_inversion_unitBallInnerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:04:10.098822+00:00
-- url     : https://prove2.me/submissions/89352cb1-8d2d-4be1-aef3-a8afb9ce6391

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
theorem _root_.solution {x : E}
    (hx : x ∈ unitBallInnerShell (d := d)) :
    HasFDerivWithinAt (EuclideanGeometry.inversion (0 : E) 1)
      (((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E))
      (unitBallInnerShell (d := d)) x := by
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    rcases hx with ⟨h1, _h2⟩
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  simpa using
    (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx0).hasFDerivWithinAt
end DeGiorgi
