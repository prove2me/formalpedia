-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.shellFormula_error_bound_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:47.972043+00:00
-- url     : https://prove2.me/submissions/7dda9c8d-562a-4cfa-8617-8f2fd42d219d

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_e9.hex_13.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_pos
import Theorems.hex_cc.hex_6b.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_lt_one
import Theorems.hex_2b.hex_9b.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_le_one_fifth
import Theorems.hex_a7.hex_a1.Thm_DeGiorgi_SmoothApproximationInternal_unitBallShellFormula_eq_zero_on_sphereTwo
import Theorems.hex_8e.hex_7b.Thm_DeGiorgi_SmoothApproximationInternal_mem_sphereTwoRadial_of_mem_badAnnulusTwo
import Theorems.hex_00.hex_43.Thm_DeGiorgi_SmoothApproximationInternal_dist_sphereTwoRadial_le_of_mem_badAnnulusTwo
import Theorems.hex_62.hex_ac.Thm_DeGiorgi_SmoothApproximationInternal_closedBall_sphereTwoRadial_subset_control
import Theorems.hex_89.hex_6b.Thm_DeGiorgi_SmoothApproximationInternal_norm_sub_le_of_fderiv_bound_closedBall
import Theorems.hex_0f.hex_71.Thm_DeGiorgi_SmoothApproximationInternal_contDiffAt_unitBallShellFormula


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
set_option maxHeartbeats 1600000
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ x ∈ sphereTwoControl (d := d),
      ‖fderiv ℝ (unitBallShellFormula (d := d) ψ) x‖ ≤ C)
    {n : ℕ} {x : E} (hx : x ∈ unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)) :
    ‖unitBallShellFormula (d := d) ψ x‖ ≤ C * unitBallApproxEps n := by
  have hsubset := closedBall_sphereTwoRadial_subset_control (d := d)
    (unitBallApproxEps_le_one_fifth n) hx
  have hDiffAt : ∀ z ∈ Metric.closedBall (sphereTwoRadial x) (unitBallApproxEps n),
      DifferentiableAt ℝ (unitBallShellFormula (d := d) ψ) z :=
    fun z hz => by
      have hznz : z ≠ (0 : E) := by
        have : 0 < ‖z‖ := by linarith [(hsubset hz).1]
        intro hz0; simpa [hz0] using this.ne'
      exact (contDiffAt_unitBallShellFormula (d := d) hψ hznz).differentiableAt (by simp)
  have hdist : dist x (sphereTwoRadial x) ≤ unitBallApproxEps n :=
    dist_sphereTwoRadial_le_of_mem_badAnnulusTwo (d := d)
      (le_of_lt (unitBallApproxEps_pos n)) (by linarith [unitBallApproxEps_lt_one n]) hx
  have hxmem : x ∈ Metric.closedBall (sphereTwoRadial x) (unitBallApproxEps n) :=
    Metric.mem_closedBall.mpr hdist
  have hmvt := norm_sub_le_of_fderiv_bound_closedBall (d := d)
    hDiffAt (fun z hz => hC z (hsubset hz)) hxmem (le_of_lt (unitBallApproxEps_pos n))
  have hy0 : unitBallShellFormula (d := d) ψ (sphereTwoRadial x) = 0 :=
    unitBallShellFormula_eq_zero_on_sphereTwo (d := d)
      (mem_sphereTwoRadial_of_mem_badAnnulusTwo (d := d) (by linarith [unitBallApproxEps_lt_one n]) hx)
  rw [hy0, sub_zero] at hmvt
  calc
    ‖unitBallShellFormula (d := d) ψ x‖ ≤ C * ‖x - sphereTwoRadial x‖ := hmvt
    _ = C * dist x (sphereTwoRadial x) := by rw [dist_eq_norm]
    _ ≤ C * unitBallApproxEps n := by gcongr
end DeGiorgi.SmoothApproximationInternal
