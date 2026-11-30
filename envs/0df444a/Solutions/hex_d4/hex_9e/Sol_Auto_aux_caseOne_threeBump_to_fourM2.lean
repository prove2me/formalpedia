-- Prove2me | solution 1 for Auto.aux_caseOne_threeBump_to_fourM2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:03.998885+00:00
-- url     : https://prove2.me/submissions/1e486689-3e12-41ef-956d-b46f431b9497

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_24.hex_bc.Thm_Auto_aux_caseOne_scaledBracketBumpReal_simul_rescale
public import Theorems.hex_bd.hex_d2.Thm_Auto_aux_caseOne_orthogonal_decay
public import Theorems.hex_7c.hex_c8.Thm_Auto_aux_caseOne_orthogonal_decay_swap
public import Theorems.hex_b1.hex_1c.Thm_Auto_aux_caseOne_threeBumpIntegral_bound
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (ht0lam : t0 ≤ lam) (ht1lam : t1 ≤ lam) :
    (∫ p : ℝ, scaledBracketBumpReal 2 lam (w0 + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) ≤
      16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0)
                (Real.sqrt 2 * w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1)
                (Real.sqrt 2 * w1)) := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_le_two : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have ht0' : 0 < Real.sqrt 2 * t0 := mul_pos hsqrt ht0
  have ht1' : 0 < Real.sqrt 2 * t1 := mul_pos hsqrt ht1
  have htriangle : 0 ≤ C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) := by
    have htilde : 0 ≤ C_bumpTriangleTilde (-(1 / 2 : ℝ)) (1 / 2) := by
      unfold C_bumpTriangleTilde
      positivity
    unfold C_bumpTriangle
    exact (Real.rpow_nonneg htilde _).trans (le_max_left _ _)
  have htwo : 0 ≤ C_twoBumpEstimate (3 / 2) (3 / 2) := by
    unfold C_twoBumpEstimate
    norm_num
    positivity
  have hC : 0 ≤ C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
      C_twoBumpEstimate (3 / 2) (3 / 2) :=
    mul_nonneg htriangle htwo
  have hres0 := aux_caseOne_scaledBracketBumpReal_simul_rescale
    (3 / 2 : ℝ) (Real.sqrt 2) t0 w1 hsqrt
  have hres1 := aux_caseOne_scaledBracketBumpReal_simul_rescale
    (3 / 2 : ℝ) (Real.sqrt 2) t1 w1 hsqrt
  have hcoord0 : (-(w0 - w1) + (w0 + w1)) / Real.sqrt 2 =
      Real.sqrt 2 * w1 := by
    apply (div_eq_iff (ne_of_gt hsqrt)).2
    calc
      -(w0 - w1) + (w0 + w1) = 2 * w1 := by ring
      _ = (Real.sqrt 2)^2 * w1 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt 2 * w1 * Real.sqrt 2 := by ring
  have hcoord1 : ((w0 - w1) + (w0 + w1)) / Real.sqrt 2 =
      Real.sqrt 2 * w0 := by
    apply (div_eq_iff (ne_of_gt hsqrt)).2
    calc
      (w0 - w1) + (w0 + w1) = 2 * w0 := by ring
      _ = (Real.sqrt 2)^2 * w0 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt 2 * w0 * Real.sqrt 2 := by ring
  have hdecay0 := aux_caseOne_orthogonal_decay (w0 - w1) (w0 + w1) lam
    (Real.sqrt 2 * t0) hlam ht0'
  have hdecay1 := aux_caseOne_orthogonal_decay_swap (w0 - w1) (w0 + w1) lam
    (Real.sqrt 2 * t1) hlam ht1'
  rw [hcoord0, hcoord1] at hdecay0 hdecay1
  have hsumNonneg : 0 ≤
      scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) *
          scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) +
        scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
          scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
        scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (Real.sqrt 2 * w1) +
        scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (Real.sqrt 2 * w1) := by
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht0')
        (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
    · exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht1')
    · exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht0')
    · exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht1')
  have hsum :
      scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) *
          scaledBracketBumpReal (3 / 2 : ℝ) t0 w1 +
        scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 w1 ≤
      8 * Real.sqrt 2 *
        (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) *
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) +
          scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
            scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
          scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (Real.sqrt 2 * w1)) := by
    calc
      scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) *
          scaledBracketBumpReal (3 / 2 : ℝ) t0 w1 +
        scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 w1 =
          Real.sqrt 2 *
            (scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) *
                scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0)
                  (Real.sqrt 2 * w1) +
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
                scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1)
                  (Real.sqrt 2 * w1)) := by
            rw [← hres0, ← hres1]
            ring
      _ ≤ Real.sqrt 2 *
          (8 * (scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) *
                scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) +
              scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
                scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0)
                  (Real.sqrt 2 * w1)) +
            8 * (scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
                scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
              scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
                scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1)
                  (Real.sqrt 2 * w1))) :=
            mul_le_mul_of_nonneg_left (add_le_add hdecay0 hdecay1) (le_of_lt hsqrt)
      _ = 8 * Real.sqrt 2 *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (Real.sqrt 2 * w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (Real.sqrt 2 * w1)) := by
            ring
  have hcoeff : 8 * Real.sqrt 2 ≤ (16 : ℝ) := by
    nlinarith
  have hscale :
      8 * Real.sqrt 2 *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (Real.sqrt 2 * w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (Real.sqrt 2 * w1)) ≤
      16 *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (Real.sqrt 2 * w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (Real.sqrt 2 * w1)) :=
    mul_le_mul_of_nonneg_right hcoeff hsumNonneg
  calc
    (∫ p : ℝ, scaledBracketBumpReal 2 lam (w0 + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) ≤
        C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2) *
            (scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) *
                scaledBracketBumpReal (3 / 2 : ℝ) t0 w1 +
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
                scaledBracketBumpReal (3 / 2 : ℝ) t1 w1) :=
      aux_caseOne_threeBumpIntegral_bound w0 w1 lam t0 t1 hlam ht0 ht1 ht0lam ht1lam
    _ ≤ C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2) *
            (8 * Real.sqrt 2 *
              (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) *
                  scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) +
                scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
                  scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
                scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
                  scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (Real.sqrt 2 * w1) +
                scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
                  scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (Real.sqrt 2 * w1))) :=
      mul_le_mul_of_nonneg_left hsum hC
    _ ≤ C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2) *
            (16 *
              (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) *
                  scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) +
                scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
                  scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
                scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
                  scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (Real.sqrt 2 * w1) +
                scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
                  scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (Real.sqrt 2 * w1))) :=
      mul_le_mul_of_nonneg_left hscale hC
    _ = 16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (Real.sqrt 2 * w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (Real.sqrt 2 * w1)) := by
      ring
end Auto
