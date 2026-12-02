-- Prove2me | solution 1 for DeGiorgi.deGiorgi_initial_energy_small_of_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:35:29.658627+00:00
-- url     : https://prove2.me/submissions/7d179096-fbd4-4812-bb40-e467202c1394

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {K lamStar I₀ : ℝ}
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hI₀_nonneg : 0 ≤ I₀)
    (hheight :
      C_DeGiorgiSmallness d K * Real.sqrt I₀ ≤ lamStar) :
    I₀ ≤
      (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
        (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) := by
  have hd_pos : 0 < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  let A : ℝ := K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))
  let B : ℝ := deGiorgiRecurrenceBase d
  have hA_pos : 0 < A := by
    dsimp [A]
    positivity
  have hB_pos : 0 < B := by
    dsimp [B, deGiorgiRecurrenceBase]
    positivity
  have hSmall_pos : 0 < C_DeGiorgiSmallness d K := by
    rw [C_DeGiorgiSmallness]
    exact mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
  have hSmall_nonneg : 0 ≤ C_DeGiorgiSmallness d K := by
    exact hSmall_pos.le
  have hheight_sq :
      (C_DeGiorgiSmallness d K * Real.sqrt I₀) ^ 2 ≤ lamStar ^ 2 := by
    exact sq_le_sq' (by nlinarith [hLamStar.le, hSmall_nonneg, Real.sqrt_nonneg I₀]) hheight
  have hsq :
      (C_DeGiorgiSmallness d K) ^ 2 * I₀ ≤ lamStar ^ 2 := by
    nlinarith [hheight_sq, Real.sq_sqrt hI₀_nonneg]
  have hE1 : (-(1 : ℝ) / (2 / (d : ℝ))) = -((d : ℝ) / 2) := by
    field_simp [hd_ne]
  have hE2 : (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) = -(((d : ℝ) ^ 2) / 4) := by
    field_simp [hd_ne]
    ring_nf
  have hAsq :
      A ^ ((d : ℝ) / 4) * A ^ ((d : ℝ) / 4) = A ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hA_pos]
    congr 1
    ring
  have hBsq :
      B ^ (((d : ℝ) ^ 2) / 8) * B ^ (((d : ℝ) ^ 2) / 8) = B ^ (((d : ℝ) ^ 2) / 4) := by
    rw [← Real.rpow_add hB_pos]
    congr 1
    ring
  have hcoeff :
      (A * lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) =
        A ^ (-((d : ℝ) / 2)) * (lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) := by
    rw [Real.mul_rpow hA_pos.le (by positivity)]
  have hlam :
      (lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) = lamStar ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hLamStar.le]
    congr 1
    field_simp [hd_ne]
    ring_nf
  have hA_cancel :
      A ^ ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add hA_pos]
    rw [show (d : ℝ) / 2 + -((d : ℝ) / 2) = 0 by ring, Real.rpow_zero]
  have hB_cancel :
      B ^ (((d : ℝ) ^ 2) / 4) * B ^ (-(((d : ℝ) ^ 2) / 4)) = 1 := by
    rw [← Real.rpow_add hB_pos]
    rw [show ((d : ℝ) ^ 2) / 4 + -(((d : ℝ) ^ 2) / 4) = 0 by ring, Real.rpow_zero]
  have hthreshold :
      (C_DeGiorgiSmallness d K) ^ 2 *
          ((deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
            (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) =
        lamStar ^ 2 := by
    rw [C_DeGiorgiSmallness, deGiorgiRecurrenceCoeff, hE1, hE2]
    change (A ^ ((d : ℝ) / 4) * B ^ (((d : ℝ) ^ 2) / 8)) ^ 2 *
          ((A * lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) *
            B ^ (-(((d : ℝ) ^ 2) / 4))) =
        lamStar ^ 2
    rw [pow_two, hcoeff, hlam]
    calc
      (A ^ ((d : ℝ) / 4) * B ^ (((d : ℝ) ^ 2) / 8)) *
            (A ^ ((d : ℝ) / 4) * B ^ (((d : ℝ) ^ 2) / 8)) *
          (A ^ (-((d : ℝ) / 2)) * lamStar ^ (2 : ℝ) * B ^ (-(((d : ℝ) ^ 2) / 4)))
          =
            (A ^ ((d : ℝ) / 4) * A ^ ((d : ℝ) / 4)) *
              (B ^ (((d : ℝ) ^ 2) / 8) * B ^ (((d : ℝ) ^ 2) / 8)) *
              (A ^ (-((d : ℝ) / 2)) * lamStar ^ (2 : ℝ) * B ^ (-(((d : ℝ) ^ 2) / 4))) := by
            ring
      _ =
            A ^ ((d : ℝ) / 2) * B ^ (((d : ℝ) ^ 2) / 4) *
              (A ^ (-((d : ℝ) / 2)) * lamStar ^ (2 : ℝ) * B ^ (-(((d : ℝ) ^ 2) / 4))) := by
            rw [hAsq, hBsq]
      _ =
            (A ^ ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2))) *
              (B ^ (((d : ℝ) ^ 2) / 4) * B ^ (-(((d : ℝ) ^ 2) / 4))) *
              lamStar ^ (2 : ℝ) := by
            ring
      _ = lamStar ^ 2 := by
            rw [hA_cancel, hB_cancel]
            simp
  have hgoal_mul :
      (C_DeGiorgiSmallness d K) ^ 2 * I₀ ≤
        (C_DeGiorgiSmallness d K) ^ 2 *
          ((deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
            (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) := by
    calc
      (C_DeGiorgiSmallness d K) ^ 2 * I₀ ≤ lamStar ^ 2 := hsq
      _ = (C_DeGiorgiSmallness d K) ^ 2 *
            ((deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
              (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) := by
            symm
            exact hthreshold
  have hSmall_sq_pos : 0 < (C_DeGiorgiSmallness d K) ^ 2 := by
    positivity
  exact le_of_mul_le_mul_left hgoal_mul hSmall_sq_pos
end DeGiorgi
