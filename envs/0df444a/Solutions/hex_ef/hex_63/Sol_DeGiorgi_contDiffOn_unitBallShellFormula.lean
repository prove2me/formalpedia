-- Prove2me | solution 1 for DeGiorgi.contDiffOn_unitBallShellFormula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:29:08.817034+00:00
-- url     : https://prove2.me/submissions/8ca8335e-46ee-426a-94aa-dab3da1d708e

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub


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
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiffOn ℝ 1 (unitBallShellFormula (d := d) u) (unitBallOuterShell (d := d)) := by
  have hnorm :
      ContDiffOn ℝ 1 (fun x : E => ‖x‖) (unitBallOuterShell (d := d)) := by
    refine ContDiffOn.norm (𝕜 := ℝ) contDiffOn_id ?_
    intro x hx
    have hx0 : 0 < ‖x‖ := by linarith [hx.1]
    intro hxz
    simp [hxz] at hx0
  have hscalar :
      ContDiffOn ℝ 1 (fun x : E => 2 - ‖x‖) (unitBallOuterShell (d := d)) :=
    contDiffOn_const.sub hnorm
  have hinv :
      ContDiffOn ℝ 1 (fun x : E => EuclideanGeometry.inversion (0 : E) 1 x)
        (unitBallOuterShell (d := d)) := by
    exact contDiffOn_const.inversion contDiffOn_const contDiffOn_id
      (fun x hx => by
        have hx0 : 0 < ‖x‖ := by linarith [hx.1]
        have hxne_norm : ‖x‖ ≠ 0 := ne_of_gt hx0
        intro hxz
        exact hxne_norm (by simpa [hxz]))
  exact hscalar.mul (hu.comp_contDiffOn hinv)
end DeGiorgi
