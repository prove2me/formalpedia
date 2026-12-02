-- Prove2me | solution 1 for DeGiorgi.norm_fderiv_unitBallExtension_le_of_mem_outerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:08:32.272094+00:00
-- url     : https://prove2.me/submissions/f1f6e4ca-306b-4fd7-b1ee-bd343db63229

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_63.hex_dd.Thm_DeGiorgi_unitBallRetraction_eq_inversion_of_mem_outerShell
import Theorems.hex_25.hex_01.Thm_DeGiorgi_norm_fderiv_inversion_le_one_of_mem_outerShell
import Theorems.hex_da.hex_00.Thm_DeGiorgi_isOpen_unitBallOuterShell
import Theorems.hex_c0.hex_7b.Thm_DeGiorgi_hasFDerivAt_unitBallCutoff_of_mem_outerShell
import Theorems.hex_ee.hex_6b.Thm_DeGiorgi_norm_fderiv_unitBallCutoff_of_mem_outerShell

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} (hu : Differentiable ℝ u) {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    ‖fderiv ℝ (unitBallExtension (d := d) u) x‖ ≤
      |u (EuclideanGeometry.inversion (0 : E) 1 x)| +
      ‖fderiv ℝ u (EuclideanGeometry.inversion (0 : E) 1 x)‖ := by
  let inv : E → E := EuclideanGeometry.inversion (0 : E) 1
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    rcases hx with ⟨h1, _h2⟩
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  have hcutoff :
      HasFDerivAt (unitBallCutoff (d := d)) (fderiv ℝ (unitBallCutoff (d := d)) x) x := by
    simpa [(hasFDerivAt_unitBallCutoff_of_mem_outerShell (d := d) hx).fderiv] using
      (hasFDerivAt_unitBallCutoff_of_mem_outerShell (d := d) hx)
  have hinv :
      HasFDerivAt inv (fderiv ℝ inv x) x := by
    simpa [inv, (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx0).fderiv] using
      (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx0)
  have hcomp :
      HasFDerivAt (fun y : E => u (inv y))
        ((fderiv ℝ u (inv x)).comp (fderiv ℝ inv x)) x := by
    exact (hu (inv x)).hasFDerivAt.comp x hinv
  have hprod := hcutoff.mul hcomp
  have hext :
      unitBallExtension (d := d) u =ᶠ[𝓝 x] fun y : E => unitBallCutoff y * u (inv y) := by
    filter_upwards [isOpen_unitBallOuterShell (d := d) |>.mem_nhds hx] with y hy
    rw [unitBallExtension, unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hy]
  have hprod_ext :
      HasFDerivAt (unitBallExtension (d := d) u)
        (unitBallCutoff x • ((fderiv ℝ u (inv x)).comp (fderiv ℝ inv x)) +
          u (inv x) • fderiv ℝ (unitBallCutoff (d := d)) x) x := by
    simpa [mul_comm, add_comm, add_left_comm, add_assoc] using hprod.congr_of_eventuallyEq hext
  rw [hprod_ext.fderiv]
  calc
    ‖unitBallCutoff x • (fderiv ℝ u (inv x)).comp (fderiv ℝ inv x) +
        u (inv x) • fderiv ℝ (unitBallCutoff (d := d)) x‖
        ≤ ‖unitBallCutoff x • (fderiv ℝ u (inv x)).comp (fderiv ℝ inv x)‖ +
          ‖u (inv x) • fderiv ℝ (unitBallCutoff (d := d)) x‖ := norm_add_le _ _
    _ = |unitBallCutoff x| * ‖(fderiv ℝ u (inv x)).comp (fderiv ℝ inv x)‖ +
          |u (inv x)| * ‖fderiv ℝ (unitBallCutoff (d := d)) x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |unitBallCutoff x| * (‖fderiv ℝ u (inv x)‖ * ‖fderiv ℝ inv x‖) +
          |u (inv x)| * ‖fderiv ℝ (unitBallCutoff (d := d)) x‖ := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ |unitBallCutoff x| * ‖fderiv ℝ u (inv x)‖ + |u (inv x)| * 1 := by
          gcongr
          · exact mul_le_of_le_one_right (norm_nonneg _) <|
              norm_fderiv_inversion_le_one_of_mem_outerShell (d := d) hx
          · exact by
              rw [norm_fderiv_unitBallCutoff_of_mem_outerShell (d := d) hx]
    _ ≤ ‖fderiv ℝ u (inv x)‖ + |u (inv x)| := by
          have hcut : |unitBallCutoff x| ≤ 1 := by
            have hcut_nonneg : 0 ≤ unitBallCutoff x := by
              unfold unitBallCutoff
              exact le_min (by positivity) (le_max_right _ _)
            rw [abs_of_nonneg hcut_nonneg]
            have hcut_le : unitBallCutoff x ≤ 1 := by
              unfold unitBallCutoff
              exact min_le_left _ _
            exact hcut_le
          nlinarith [norm_nonneg (fderiv ℝ u (inv x)), abs_nonneg (u (inv x))]
    _ = |u (inv x)| + ‖fderiv ℝ u (inv x)‖ := by ring
end DeGiorgi
