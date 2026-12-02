-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.exists_fun_error_bound_badSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:45.364281+00:00
-- url     : https://prove2.me/submissions/b999cc71-35d6-4bc4-b0c5-cdbcc31bda73

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_e9.hex_13.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_pos
import Theorems.hex_2b.hex_9b.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_le_one_fifth
import Theorems.hex_5d.hex_c3.Thm_DeGiorgi_SmoothApproximationInternal_exactUnitBallExtensionModel_eq_unitBallExtension
import Theorems.hex_a1.hex_72.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet
import Theorems.hex_b3.hex_59.Thm_DeGiorgi_SmoothApproximationInternal_exists_shellSubPsi_error_bound
import Theorems.hex_df.hex_93.Thm_DeGiorgi_SmoothApproximationInternal_exists_shellFormula_error_bound
import Theorems.hex_22.hex_1a.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_eq_one_of_norm_ge
import Theorems.hex_ee.hex_0a.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_le_one
import Theorems.hex_62.hex_47.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_nonneg
import Theorems.hex_a0.hex_b6.Thm_DeGiorgi_SmoothApproximationInternal_sphereTwoBlend_eq_one_of_mem_ball
import Theorems.hex_02.hex_83.Thm_DeGiorgi_SmoothApproximationInternal_sphereTwoBlend_le_one
import Theorems.hex_a5.hex_ba.Thm_DeGiorgi_SmoothApproximationInternal_sphereTwoBlend_nonneg


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
set_option maxHeartbeats 800000
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x,
        ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
            exactUnitBallExtensionModel (d := d) ψ x‖
          ≤ (unitBallBadSet (d := d) (unitBallApproxEps n)).indicator (fun _ => C) x := by
  rcases exists_shellSubPsi_error_bound (d := d) hψ with ⟨C1, hC1_nonneg, hC1⟩
  rcases exists_shellFormula_error_bound (d := d) hψ with ⟨C2, hC2_nonneg, hC2⟩
  refine ⟨max (C1 / 5) (C2 / 5), by positivity, ?_⟩
  intro n x
  by_cases hbad : x ∈ unitBallBadSet (d := d) (unitBallApproxEps n)
  · rw [Set.indicator_of_mem hbad]
    rcases hbad with hx1 | hx2
    · have hεsmall : unitBallApproxEps n ≤ (1 / 5 : ℝ) := unitBallApproxEps_le_one_fifth n
      have hxball2 : x ∈ Metric.ball (0 : E) (2 - unitBallApproxEps n) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith [hx1.2, hεsmall]
      have hβ2 : sphereTwoBlend (d := d) (unitBallApproxEps n) x = 1 :=
        sphereTwoBlend_eq_one_of_mem_ball (d := d) (unitBallApproxEps_pos n) hxball2
      by_cases hxle1 : ‖x‖ ≤ 1
      · have hxclosed : x ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hxle1
        have hEq :
            smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x =
              sphereOneBlend (d := d) (unitBallApproxEps n) x *
                (unitBallShellFormula (d := d) ψ x - ψ x) := by
          unfold smoothUnitBallExtensionApprox exactUnitBallExtensionModel exactUnitBallShellOrZero
          simp [hβ2, hxclosed, sub_eq_add_neg]; ring
        calc ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x‖
              = ‖sphereOneBlend (d := d) (unitBallApproxEps n) x *
                  (unitBallShellFormula (d := d) ψ x - ψ x)‖ := by rw [hEq]
          _ ≤ ‖unitBallShellFormula (d := d) ψ x - ψ x‖ := by
                rw [norm_mul, Real.norm_eq_abs]
                nlinarith [abs_of_nonneg (sphereOneBlend_nonneg (d := d) (ε := unitBallApproxEps n) (x := x)),
                  sphereOneBlend_le_one (d := d) (ε := unitBallApproxEps n) (x := x),
                  norm_nonneg (unitBallShellFormula (d := d) ψ x - ψ x)]
          _ ≤ C1 * unitBallApproxEps n := hC1 n x hx1
          _ ≤ max (C1 / 5) (C2 / 5) := by
                have := unitBallApproxEps_le_one_fifth n
                exact le_trans (by nlinarith [hC1_nonneg]) (le_max_left _ _)
      · have hxOuter : x ∈ unitBallOuterShell (d := d) := ⟨by linarith, by linarith [hx1.2, hεsmall]⟩
        have hEq :
            smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x =
              (1 - sphereOneBlend (d := d) (unitBallApproxEps n) x) *
                (ψ x - unitBallShellFormula (d := d) ψ x) := by
          unfold smoothUnitBallExtensionApprox exactUnitBallExtensionModel exactUnitBallShellOrZero
          simp [hβ2, hxOuter, hxle1, sub_eq_add_neg]; ring
        calc ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x‖
              = ‖(1 - sphereOneBlend (d := d) (unitBallApproxEps n) x) *
                  (ψ x - unitBallShellFormula (d := d) ψ x)‖ := by rw [hEq]
          _ ≤ ‖ψ x - unitBallShellFormula (d := d) ψ x‖ := by
                rw [norm_mul, Real.norm_eq_abs]
                have h1 : |1 - sphereOneBlend (d := d) (unitBallApproxEps n) x| ≤ 1 := by
                  rw [abs_of_nonneg (by linarith [sphereOneBlend_le_one (d := d) (ε := unitBallApproxEps n) (x := x)])]
                  linarith [sphereOneBlend_nonneg (d := d) (ε := unitBallApproxEps n) (x := x)]
                nlinarith [norm_nonneg (ψ x - unitBallShellFormula (d := d) ψ x)]
          _ = ‖unitBallShellFormula (d := d) ψ x - ψ x‖ := norm_sub_rev _ _
          _ ≤ C1 * unitBallApproxEps n := hC1 n x hx1
          _ ≤ max (C1 / 5) (C2 / 5) := by
                have := unitBallApproxEps_le_one_fifth n
                exact le_trans (by nlinarith [hC1_nonneg]) (le_max_left _ _)
    · have hεsmall : unitBallApproxEps n ≤ (1 / 5 : ℝ) := unitBallApproxEps_le_one_fifth n
      have hβ1 : sphereOneBlend (d := d) (unitBallApproxEps n) x = 1 := by
        apply sphereOneBlend_eq_one_of_norm_ge (d := d) (unitBallApproxEps_pos n); linarith [hx2.1]
      have hnotclosed1 : x ∉ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [hx2.1, hεsmall]
      by_cases hxlt2 : ‖x‖ < 2
      · have hxOuter : x ∈ unitBallOuterShell (d := d) := ⟨by linarith [hx2.1], hxlt2⟩
        have hExactModel :
            exactUnitBallExtensionModel (d := d) ψ x = unitBallShellFormula (d := d) ψ x := by
          unfold exactUnitBallExtensionModel exactUnitBallShellOrZero
          simp [hxOuter, hnotclosed1]
        have hEq :
            smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x =
              (sphereTwoBlend (d := d) (unitBallApproxEps n) x - 1) *
                unitBallShellFormula (d := d) ψ x := by
          rw [hExactModel]; unfold smoothUnitBallExtensionApprox; simp [hβ1, sub_eq_add_neg]; ring
        calc ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x‖
              = ‖(sphereTwoBlend (d := d) (unitBallApproxEps n) x - 1) *
                  unitBallShellFormula (d := d) ψ x‖ := by rw [hEq]
          _ ≤ ‖unitBallShellFormula (d := d) ψ x‖ := by
                rw [norm_mul, Real.norm_eq_abs, abs_sub_comm]
                have h1 : |1 - sphereTwoBlend (d := d) (unitBallApproxEps n) x| ≤ 1 := by
                  rw [abs_of_nonneg (by linarith [sphereTwoBlend_le_one (d := d) (ε := unitBallApproxEps n) (x := x)])]
                  linarith [sphereTwoBlend_nonneg (d := d) (ε := unitBallApproxEps n) (x := x)]
                nlinarith [norm_nonneg (unitBallShellFormula (d := d) ψ x)]
          _ ≤ C2 * unitBallApproxEps n := hC2 n x hx2
          _ ≤ max (C1 / 5) (C2 / 5) := by
                have := unitBallApproxEps_le_one_fifth n
                exact le_trans (by nlinarith [hC2_nonneg]) (le_max_right _ _)
      · have hxge2 : 2 ≤ ‖x‖ := by linarith
        have hnotOuter : x ∉ unitBallOuterShell (d := d) := fun h => not_lt_of_ge hxge2 h.2
        have hExactModel :
            exactUnitBallExtensionModel (d := d) ψ x = 0 := by
          unfold exactUnitBallExtensionModel exactUnitBallShellOrZero
          simp [hnotclosed1, hnotOuter]
        have hEq :
            smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x =
              sphereTwoBlend (d := d) (unitBallApproxEps n) x *
                unitBallShellFormula (d := d) ψ x := by
          rw [hExactModel]; unfold smoothUnitBallExtensionApprox; simp [hβ1, sub_eq_add_neg]
        calc ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x‖
              = ‖sphereTwoBlend (d := d) (unitBallApproxEps n) x *
                  unitBallShellFormula (d := d) ψ x‖ := by rw [hEq]
          _ ≤ ‖unitBallShellFormula (d := d) ψ x‖ := by
                rw [norm_mul, Real.norm_eq_abs]
                nlinarith [abs_of_nonneg (sphereTwoBlend_nonneg (d := d) (ε := unitBallApproxEps n) (x := x)),
                  sphereTwoBlend_le_one (d := d) (ε := unitBallApproxEps n) (x := x),
                  norm_nonneg (unitBallShellFormula (d := d) ψ x)]
          _ ≤ C2 * unitBallApproxEps n := hC2 n x hx2
          _ ≤ max (C1 / 5) (C2 / 5) := by
                have := unitBallApproxEps_le_one_fifth n
                exact le_trans (by nlinarith [hC2_nonneg]) (le_max_right _ _)
  · rw [Set.indicator_of_notMem hbad]
    rw [smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet (d := d) hbad,
      ← exactUnitBallExtensionModel_eq_unitBallExtension (d := d) (ψ := ψ)]
    simp
end DeGiorgi.SmoothApproximationInternal
