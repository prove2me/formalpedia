-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.shellSubPsi_error_bound_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:32.410879+00:00
-- url     : https://prove2.me/submissions/8bcd5536-aee6-4ec7-b966-0af0b48c7335

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_e9.hex_13.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_pos
import Theorems.hex_cc.hex_6b.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_lt_one
import Theorems.hex_2b.hex_9b.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_le_one_fifth
import Theorems.hex_49.hex_65.Thm_DeGiorgi_SmoothApproximationInternal_unitBallShellFormula_eq_on_sphereOne
import Theorems.hex_f4.hex_86.Thm_DeGiorgi_SmoothApproximationInternal_mem_sphereOneRadial_of_mem_badAnnulusOne
import Theorems.hex_d2.hex_fb.Thm_DeGiorgi_SmoothApproximationInternal_dist_sphereOneRadial_le_of_mem_badAnnulusOne
import Theorems.hex_80.hex_9e.Thm_DeGiorgi_SmoothApproximationInternal_closedBall_sphereOneRadial_subset_control
import Theorems.hex_89.hex_6b.Thm_DeGiorgi_SmoothApproximationInternal_norm_sub_le_of_fderiv_bound_closedBall
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_0f.hex_71.Thm_DeGiorgi_SmoothApproximationInternal_contDiffAt_unitBallShellFormula


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
set_option maxHeartbeats 1600000
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ x ∈ sphereOneControl (d := d),
      ‖fderiv ℝ (fun y => unitBallShellFormula (d := d) ψ y - ψ y) x‖ ≤ C)
    {n : ℕ} {x : E} (hx : x ∈ unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) :
    ‖unitBallShellFormula (d := d) ψ x - ψ x‖ ≤ C * unitBallApproxEps n := by
  have hsubset := closedBall_sphereOneRadial_subset_control (d := d)
    (unitBallApproxEps_le_one_fifth n) hx
  have hDiffAt : ∀ z ∈ Metric.closedBall (sphereOneRadial x) (unitBallApproxEps n),
      DifferentiableAt ℝ (fun w => unitBallShellFormula (d := d) ψ w - ψ w) z :=
    fun z hz => by
      have hznz : z ≠ (0 : E) := by
        have : 0 < ‖z‖ := by linarith [(hsubset hz).1]
        intro hz0; simpa [hz0] using this.ne'
      exact DifferentiableAt.sub
        ((contDiffAt_unitBallShellFormula (d := d) hψ hznz).differentiableAt (by simp))
        (hψ.differentiable (by simp) |>.differentiableAt)
  have hdist : dist x (sphereOneRadial x) ≤ unitBallApproxEps n :=
    dist_sphereOneRadial_le_of_mem_badAnnulusOne (d := d)
      (le_of_lt (unitBallApproxEps_pos n)) (unitBallApproxEps_lt_one n) hx
  have hxmem : x ∈ Metric.closedBall (sphereOneRadial x) (unitBallApproxEps n) :=
    Metric.mem_closedBall.mpr hdist
  have hmvt := norm_sub_le_of_fderiv_bound_closedBall (d := d)
    hDiffAt (fun z hz => hC z (hsubset hz)) hxmem (le_of_lt (unitBallApproxEps_pos n))
  have hy0 : unitBallShellFormula (d := d) ψ (sphereOneRadial x) - ψ (sphereOneRadial x) = 0 :=
    by simp [unitBallShellFormula_eq_on_sphereOne (d := d)
      (mem_sphereOneRadial_of_mem_badAnnulusOne (d := d) (unitBallApproxEps_lt_one n) hx)]
  rw [hy0, sub_zero] at hmvt
  calc
    ‖unitBallShellFormula (d := d) ψ x - ψ x‖ ≤ C * ‖x - sphereOneRadial x‖ := hmvt
    _ = C * dist x (sphereOneRadial x) := by rw [dist_eq_norm]
    _ ≤ C * unitBallApproxEps n := by gcongr
end DeGiorgi.SmoothApproximationInternal
