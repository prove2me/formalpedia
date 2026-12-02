-- Prove2me | solution 1 for DeGiorgi.hasFDerivAt_unitBallCutoff_of_mem_outerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:05:57.510092+00:00
-- url     : https://prove2.me/submissions/2ff6f23a-5859-4e73-ac83-5094f1946136

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_53.hex_8d.Thm_DeGiorgi_unitBallCutoff_eq_two_sub_norm_of_mem_outerShell
import Theorems.hex_da.hex_00.Thm_DeGiorgi_isOpen_unitBallOuterShell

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
    (hx : x ∈ unitBallOuterShell (d := d)) :
    HasFDerivAt (unitBallCutoff (d := d)) (-(fderiv ℝ (fun y : E => ‖y‖) x)) x := by
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    rcases hx with ⟨h1, _h2⟩
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  have hnorm : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    differentiableAt_id.norm ℝ hx0
  have hfd_annulus :
      HasFDerivAt (fun y : E => 2 - ‖y‖) (-(fderiv ℝ (fun y : E => ‖y‖) x)) x := by
    simpa using hnorm.hasFDerivAt.const_sub (2 : ℝ)
  have heq :
      unitBallCutoff (d := d) =ᶠ[𝓝 x] fun y : E => 2 - ‖y‖ := by
    filter_upwards [isOpen_unitBallOuterShell (d := d) |>.mem_nhds hx] with y hy
    exact unitBallCutoff_eq_two_sub_norm_of_mem_outerShell (d := d) hy
  exact hfd_annulus.congr_of_eventuallyEq heq
end DeGiorgi
